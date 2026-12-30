import LGDeck

/-! # Disjoint cuffs and the twist law in homology -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}

namespace Tours
variable (s : Tours d c rank) (n : Primitive.Named g c q) (m : Match a g c q rank)

include m in
theorem disjoint {p t : ℕ} (hp : p ∈ c) (ht : t ∈ c) :
    form (s.side p) (s.side t) = 0 := by
  obtain ⟨_,_,sub,_,u,_⟩ := layoutFacts m.layout
  have nc : cross p t = false := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp u p hp) t ht
  have h : a.meet (rank p) (rank t) = 0 := by
    rw [m.meets _ (sub hp) _ (sub ht),if_neg (by simp [nc])]
  have y := a.absolute (le_trans (le_of_eq h) (by decide))
  have v : form (a.v (rank p)) (a.v (rank t)) = 0 :=
    Int.natAbs_eq_zero.mp (y.trans h)
  simp only [side,map_zsmul,app_z,v,smul_zero]

include m in
theorem neutral (j : ℕ) (r : Lift) (w : Mark.L) (h : w ⊆ c) (p : ℕ) (hp : p ∈ c) :
    form (s.sum j r w) (s.side p) = 0 := by
  induction w with
  | nil => simp [sum]
  | cons k t ih =>
    obtain ⟨hk,ht⟩ := List.cons_subset.mp h
    specialize ih ht
    unfold sum at *
    simp only [List.map_cons,List.sum_cons,map_add,map_zsmul,AddMonoidHom.add_apply,
      app_z,s.disjoint m hk hp,smul_zero,ih,add_zero]

include n m in
theorem read (j : ℕ) (hj : j < 7) (r : Lift) (p : ℕ) (hp : p ∈ c) :
    form (d.ab (s.word j r)) (s.side p) = flow c j p := by
  rw [s.read_word,map_sub,AddMonoidHom.sub_apply,
    s.neutral m _ _ _ ((Strip.check n).1 ⟨j,hj⟩).2.1 p hp,sub_zero]
  exact s.incidence j hj p hp

theorem off (j : ℕ) (r : Lift) (p : ℕ) (k : ℤ) (w : Mark.L) (h : p ∉ w) :
    s.sum j (spin j (Function.update r p (r p + 2*k))) w = s.sum j (spin j r) w := by
  unfold sum
  apply congrArg List.sum
  exact List.map_congr_left fun t ht => by
    rw [not_here j r p k t (fun e : t=p => h (e ▸ ht))]

theorem on (j : ℕ) (r : Lift) (p : ℕ) (k : ℤ) (w : Mark.L) (nd : w.Nodup) (h : p ∈ w) :
    s.sum j (spin j (Function.update r p (r p + 2*k))) w =
      s.sum j (spin j r) w + (k * flow c j p) • s.side p := by
  induction w with
  | nil => simp at h
  | cons t w ih =>
    have e (v : Lift) : s.sum j v (t::w) = (v t * flow c j t) • s.side t + s.sum j v w := by
      simp [sum]
    rw [e,e]
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with h|h
    · subst t
      rw [s.off j r p k w fresh,Strip.update,add_mul,add_smul]
      abel
    · rw [not_here _ _ _ _ _ (fun e : t = p => fresh (e.symm ▸ h)),ih sub h,add_assoc]

include n in
theorem change (j : ℕ) (hj : j < 7) (r : Lift) (p : ℕ) (hp : p ∈ c) (k : ℤ) :
    d.ab (s.word j (Function.update r p (r p + 2*k))) =
      d.ab (s.word j r) - (k*flow c j p) • s.side p := by
  obtain ⟨nd,_,offslot⟩ := (Strip.check n).1 ⟨j,hj⟩
  rw [s.read_word,s.read_word]
  by_cases h : p ∈ slots c j
  · rw [s.on j r p k _ nd h,sub_add_eq_sub_sub]
  · rw [s.off j r p k _ h,show flow c j p = 0 from offslot p hp h]
    simp

#print axioms change

end Tours
end
end Klein.Pants.Weave

