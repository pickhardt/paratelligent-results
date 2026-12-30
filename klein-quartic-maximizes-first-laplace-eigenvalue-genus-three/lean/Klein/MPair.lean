import MAssemble

/-! Two disjoint quadrilaterals cannot disagree at just one shared
cuff. Reflection supplies the pairing formula even before any
simultaneous identification of the three quadrilaterals. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}
namespace Joint.PiecesOn
variable {n : Primitive.Named g c q} {m : Match C.surface g c q rank} {x : Point}
variable (P : PiecesOn a n m x)


def physical (J : Frames a) : Double c :=
  ((P.mirror.flip n).reflection (P.stems J) n).double n m

def twice (t : ℕ) : Lift := fun p => 2 * P.winding t p

theorem evenTurns {t : ℕ} (ht : t ∈ q) :
    Legal c (circuitOf c t) (P.twice t) := by
  intro p _
  rw [if_neg (not_lt.mpr (Transit.quads n _ ht).2.1)]
  exact ⟨P.winding t p, two_mul _⟩

theorem loop (J : Frames a) {t : ℕ} (ht : t ∈ q) :
    (P.physical J).loop (circuitOf c t) (P.twice t) =
      (P.quad t ht).dir • C.v (rank t) := by
  let j := circuitOf c t
  have eq : spin j (P.twice t) = P.winding t := by
    funext p
    have b : ¬ j.val < 4 := not_lt.mpr (Transit.quads n _ ht).2.1
    simp only [spin,twice,Strip.base,if_neg b]; omega
  have hg := (layoutFacts m.layout).2.2.2.1 ht
  have tc := (Transit.quads n _ ht).1
  change D.ab (((P.stems J).tours n).word j (P.twice t)) = _
  rw [(P.stems J).expanded n j.val j.isLt,eq,P.active hg tc]
  have e := congrArg D.ab ((P.quad t ht).close J n m hg tc)
  rw [D.ab_mul,D.ab_mul _ (route _ _),D.ab_power,
    show D.ab (D.axis (rank t)) = C.v (rank t) from D.axial _,add_comm _ (D.ab ((P.quad t ht).atGate _))] at e
  exact (add_left_cancel e).symm

def cost (t u p : ℕ) : ℤ :=
  (P.twice t p - P.twice u p) * flow c (circuitOf c t) p * flow c (circuitOf c u) p

theorem sum_zero (J : Frames a) {t u : ℕ} (ht : t ∈ q) (hu : u ∈ q) :
    (c.map (P.cost t u)).sum = 0 := by
  have d := m.disjoint ht hu
  have z : form (C.v (rank t)) (C.v (rank u)) = 0 :=
    Int.natAbs_eq_zero.mp ((C.surface.absolute (le_trans (le_of_eq d) (by decide))).trans d)
  have e := Star.relation (P.physical J) (layoutFacts m.layout).2.1 _ _
    (circuitOf c t).isLt (circuitOf c u).isLt _ _ (P.evenTurns ht) (P.evenTurns hu)
  rw [P.loop J ht, P.loop J hu, map_zsmul form, app_z, map_zsmul, z, smul_zero, smul_zero, mul_zero] at e
  exact e.symm

private theorem more (f : ℕ → ℤ) {p : ℕ} (hp : p ∈ c)
    (s : (c.map f).sum = 0) (nz : f p ≠ 0) : ∃ r ∈ c, r ≠ p ∧ f r ≠ 0 := by
  by_contra! h
  have aux (w : List ℕ) (sub : w ⊆ c) :
      (w.map f).sum = (w.count p : ℤ) * f p := by
    induction w with
    | nil => simp
    | cons z w ih =>
      obtain ⟨hz,sub⟩ := List.cons_subset.mp sub
      rw [List.map_cons,List.sum_cons,ih sub,List.count_cons]
      by_cases e : z = p
      · subst z; simp; ring
      · simp [e,h _ hz e]
  rw [aux c (List.Subset.refl c)] at s
  have pos : 0 < c.count p := List.count_pos_iff.mpr hp
  exact (mul_ne_zero (by omega : (c.count p : ℤ) ≠ 0) nz) s

theorem second (J : Frames a) {p t u : ℕ} (hp : p ∈ c) (ht : t ∈ q) (hu : u ∈ q)
    (pt : p ∈ itineraryOf c t) (pu : p ∈ itineraryOf c u)
    (ne : P.winding t p ≠ P.winding u p) :
    ∃ r, r ≠ p ∧ r ∈ itineraryOf c t ∧ r ∈ itineraryOf c u ∧ P.winding t r ≠ P.winding u r := by
  have nz : P.cost t u p ≠ 0 := by
    unfold cost twice
    apply mul_ne_zero
    · apply mul_ne_zero
      · omega
      · rcases (Rim.table n (circuitOf c t) p pt).2.1 with f|f <;> rw [f] <;> decide
    · rcases (Rim.table n (circuitOf c u) p pu).2.1 with f|f <;> rw [f] <;> decide
  obtain ⟨r,hr,d,e⟩ := more _ hp (P.sum_zero J ht hu) nz
  unfold cost twice at e
  refine ⟨r,d,?_,?_,?_⟩
  · by_contra bad
    exact e (by rw [((Strip.check n).1 (circuitOf c t)).2.2 r hr bad,mul_zero,zero_mul])
  · by_contra bad
    exact e (by rw [((Strip.check n).1 (circuitOf c u)).2.2 r hr bad,mul_zero])
  · intro bad
    exact e (by rw [bad,sub_self,zero_mul,zero_mul])

#print axioms second
end Joint.PiecesOn
end
end Klein.Pants.Weave.Paving
