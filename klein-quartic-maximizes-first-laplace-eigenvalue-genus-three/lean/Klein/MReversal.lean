import MOrient

/-! # Uniqueness of the cuff orientations

A change of coherent directions has constant sign along each
triangle. The three triangles through vertex zero connect all cuffs. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000

variable {l : ℕ → ℝ} {a : Surface l} {g c q : Mark.L} {rank : ℕ → ℕ}
  {d e : ℕ → ℤ}

namespace BaseTests

theorem ratio {A B s t : ℤ} {x y : Coordinates}
    (hA : Mark.Sign A) (hB : Mark.Sign B) (hs : Mark.Sign s) (ht : Mark.Sign t)
    (nz : form x y ≠ 0)
    (eq : form (A • x) (s • y) = form (B • x) (t • y)) : s*t = A*B := by
  simp only [map_zsmul,app_z] at eq
  simp only [zsmul_eq_mul,Int.cast_id,←mul_assoc] at eq
  have h := mul_right_cancel₀ nz eq
  rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;>
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num at h ⊢

theorem same_row (n : Primitive.Named g c q) (m : Match a g c q rank)
    (sd : ∀ p ∈ c, Mark.Sign (d p)) (se : ∀ p ∈ c, Mark.Sign (e p))
    (bd : CuffBalance a c rank d) (be : CuffBalance a c rank e)
    (j : Fin 7) (i k : Fin 6) (hi : Routing.matrix j i ≠ 0) (hk : Routing.matrix j k ≠ 0) :
    d (name c i) * e (name c i) = d (name c k) * e (name c k) := by
  obtain ⟨t,ht,tc,hj⟩ := (routeFacts n).1 j
  obtain ⟨A,hA,ha⟩ := directions_of_balance n m d sd bd _ ht tc
  obtain ⟨B,hB,hb⟩ := directions_of_balance n m e se be _ ht tc
  have value (r : Fin 6) (hr : Routing.matrix j r ≠ 0) :
      d (name c r) * e (name c r) = A*B := by
    obtain ⟨hp,hp'⟩ := (Routing.columns n).2.1 j r
    refine ratio hA hB (sd _ hp) (se _ hp) ?_ ((ha _ hp).trans (hb _ hp).symm)
    intro z
    have u := table_abs n m _ ht tc _ hp
    rw [z,hj,hp'] at u
    exact hr (Int.natAbs_eq_zero.mp u.symm)
  exact (value i hi).trans (value k hk).symm

end BaseTests

/-- Two coherent sets of orientations of the same cuffs can differ
only by simultaneous reversal. -/
theorem same_directions (n : Primitive.Named g c q) (m : Match a g c q rank)
    (sd : ∀ p ∈ c, Mark.Sign (d p)) (se : ∀ p ∈ c, Mark.Sign (e p))
    (bd : CuffBalance a c rank d) (be : CuffBalance a c rank e) :
    ∃ z : ℤ, Mark.Sign z ∧ ∀ p ∈ c, e p = z * d p := by
  have row := BaseTests.same_row n m sd se bd be
  let r := fun k : Fin 6 => d (name c k) * e (name c k)
  have one : r 1 = r 0 := row 0 1 0 (by decide) (by decide)
  have same (k : Fin 6) : r k = r 0 := by
    fin_cases k
    · rfl
    · exact one
    · exact row 1 2 0 (by decide) (by decide)
    · exact row 0 3 0 (by decide) (by decide)
    · exact row 1 4 0 (by decide) (by decide)
    · exact (row 2 5 1 (by decide) (by decide)).trans one
  refine ⟨r 0,?_,?_⟩
  · have hp := ((Routing.columns n).2.1 0 0).1
    unfold r
    rcases sd _ hp with h|h <;> rcases se _ hp with u|u <;> rw [h,u] <;> unfold Mark.Sign <;> decide
  · intro p hp
    obtain ⟨k,rfl⟩ := (Routing.columns n).1 p hp
    rw [←same k]
    unfold r
    rcases sd _ hp with h|h <;> rw [h] <;> ring

/-- One sign for each of the nineteen labels. -/
structure SignedTable (a : Surface l) (g c : Mark.L) (rank : ℕ → ℕ) (dir : ℕ → ℤ) : Prop where
  unit : ∀ t ∈ g, Mark.Sign (dir t)
  balance : CuffBalance a c rank dir
  reads : ∀ t ∈ g, t ∉ c → ∀ p ∈ c,
    form (dir t • a.v (rank t)) (dir p • a.v (rank p)) = flow c (circuitOf c t) p

theorem signed_table (n : Primitive.Named g c q) (m : Match a g c q rank) :
    ∃ dir : ℕ → ℤ, SignedTable a g c rank dir := by
  obtain ⟨s,sg,bal,h⟩ := simultaneous_directions n m
  choose! f hf r using h
  let dir := fun i => if i ∈ c then s i else f i
  have sub (p) (hp : p ∈ c) : dir p = s p := if_pos hp
  have same (k : ℕ) : dir (name c k) = s (name c k) := by
    apply sub
    have h' := ((Routing.columns n).2.1 0 ⟨k%6,by omega⟩).1
    simpa only [name,Nat.mod_mod] using h'
  refine ⟨dir,?_,?_,?_⟩
  · intro t ht
    by_cases tc : t ∈ c
    · rw [sub _ tc]; exact sg _
    · rw [show dir t = f t from if_neg tc]; exact hf _ ht tc
  · simpa only [CuffBalance,same] using bal
  · intro t ht tc p hp
    rw [sub _ hp,show dir t = f t from if_neg tc]
    exact r _ ht tc _ hp

theorem SignedTable.unique (n : Primitive.Named g c q) (m : Match a g c q rank)
    (D : SignedTable a g c rank d) (E : SignedTable a g c rank e) :
    ∃ z : ℤ, Mark.Sign z ∧ ∀ t ∈ g, e t = z * d t := by
  have sub := (layoutFacts m.layout).2.2.1
  obtain ⟨z,hz,cuffs⟩ := same_directions n m
    (fun i hi => D.unit i (sub hi)) (fun i hi => E.unit i (sub hi)) D.balance E.balance
  refine ⟨z,hz,?_⟩
  intro t ht
  by_cases tc : t ∈ c
  · exact cuffs t tc
  obtain ⟨hp,hh⟩ := (Routing.columns n).2.2 (circuitOf c t)
  have nz : form (a.v (rank t)) (a.v (rank (name c (Routing.witness (circuitOf c t))))) ≠ 0 := by
    intro u
    have z' := table_abs n m _ ht tc _ hp
    rw [u,hh] at z'
    contradiction
  have ratio := BaseTests.ratio (D.unit _ ht) (E.unit _ ht) (D.unit _ (sub hp)) (E.unit _ (sub hp)) nz
    ((D.reads _ ht tc _ hp).trans (E.reads _ ht tc _ hp).symm)
  rw [cuffs _ hp] at ratio
  rcases D.unit _ (sub hp) with u|u <;> rcases D.unit t ht with v|v <;>
    rw [u,v] at ratio <;> rw [v] <;> simp at ratio ⊢ <;> omega

#print axioms same_directions
#print axioms signed_table
#print axioms SignedTable.unique
end
end Klein.Pants.Weave.Paving
