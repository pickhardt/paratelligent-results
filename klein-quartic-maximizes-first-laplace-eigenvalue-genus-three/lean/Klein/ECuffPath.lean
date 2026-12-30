import EVariation
import DCircle
import DWrap
import DJump

/-! # A strand following a cuff through arbitrary real parameters

Each signed half of a cuff has a unit-speed parametrization. For two
points on opposite halves the routes through the two seam endpoints
give complementary bounds. This also handles a change of period in
the real lifts of the endpoints.
-/

namespace Klein.Hexagonal.KleinMap
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 18000

variable (p : Marking) (i : Fin 6) (e : Bool)

private theorem bank_short (b : Bool) {s t : ℝ}
    (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i)) :
    dist (cuffBank p i e b s) (cuffBank p i e b t) ≤ |s-t| := by
  have h := rim_cost (s:=s) (t:=t) p (terminal i e).1 (terminal i e).2
  rw [terminal_edge] at h
  rw [← h hs ht]
  exact (net p).realized (.inside (terminal i e).1 b (rim (terminal i e).2 (width p i) s)
    (rim (terminal i e).2 (width p i) t))

private theorem bank_via (b c : Bool) {s t z : ℝ}
    (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i))
    (hz : z ∈ Icc 0 (width p i)) (h : z = 0 ∨ z = width p i) :
    dist (cuffBank p i e b s) (cuffBank p i e c t) ≤ |s-z| + |z-t| := by
  have eq : cuffBank p i e b z = cuffBank p i e c z := by
    by_cases hb : b = c
    · rw [hb]
    have hbc : c = !b := by cases b <;> cases c <;> simp_all
    rw [hbc]
    unfold cuffBank bank
    rcases h with rfl|rfl
    · rw [left_seam]
      exact seams p _ b _ _
    · rw [right_seam _ (width_pos p i)]
      exact seams p _ b _ _
  apply (dist_triangle _ (cuffBank p i e b z) _).trans
  exact add_le_add (bank_short p i e b hs hz) (by rw [eq]; exact bank_short p i e c hz ht)

private theorem bank_complement (b c : Bool) {s t : ℝ}
    (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i)) :
    dist (cuffBank p i e b s) (cuffBank p i e c t) ≤ |signed b s - signed c t| ∧
    dist (cuffBank p i e b s) (cuffBank p i e c t) + |signed b s - signed c t| ≤
      2 * width p i := by
  by_cases h : b = c
  · subst c
    rw [← signed_sub, signed_abs]
    have k := bank_short p i e b hs ht
    have q : |s-t| ≤ width p i := by
      rw [abs_le]
      constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]
    exact ⟨k,by linarith only [k,q]⟩
  have d : |signed b s - signed c t| = s+t := by
    cases b <;> cases c
    · exact (h rfl).elim
    · change |-s-t| = _
      rw [abs_of_nonpos (by linarith only [hs.1,ht.1])]
      ring
    · change |s - -t| = _
      rw [sub_neg_eq_add,abs_of_nonneg (add_nonneg hs.1 ht.1)]
    · exact (h rfl).elim
  rw [d]
  have hw := (width_pos p i).le
  have q := bank_via p i e b c hs ht ⟨le_rfl,hw⟩ (Or.inl rfl)
  have r := bank_via p i e b c hs ht ⟨hw,le_rfl⟩ (Or.inr rfl)
  rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg hs.1,abs_of_nonneg ht.1] at q
  rw [abs_of_nonpos (sub_nonpos.mpr hs.2),abs_of_nonneg (sub_nonneg.mpr ht.2)] at r
  exact ⟨q,by linarith only [r]⟩

/-- The real arclength parametrization of either cuff bank, extended
periodically along both halves, is globally nonexpanding. -/
theorem cuff_short (t u : ℝ) :
    dist (cuffCircle p i e t) (cuffCircle p i e u) ≤ |t-u| := by
  obtain ⟨b,s,hs,ht,eq⟩ := cuffCircle_rep p i e t
  obtain ⟨c,r,hr,hu,er⟩ := cuffCircle_rep p i e u
  rw [eq,er]
  have k := bank_complement p i e b c hs hr
  let d := signed b s - signed c r
  have m : (((t-u)-d : ℝ) : AddCircle (2 * width p i)) = 0 := by
    unfold d
    rw [AddCircle.coe_sub,AddCircle.coe_sub,AddCircle.coe_sub,ht,hu,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp m
  rw [zsmul_eq_mul] at hn
  rcases lt_or_ge |(t-u)-d| (2 * width p i) with small|large
  · rw [sub_eq_zero.mp (period_small (width_pos p i) small hn.symm)]
    exact k.1
  · have h : |(t-u)-d| ≤ |t-u| + |d| := by
      rw [sub_eq_add_neg (t-u),← abs_neg d]
      exact abs_add_le _ _
    exact le_of_add_le_add_right (k.2.trans (large.trans h))

theorem cuff_strand (t u : ℝ) :
    ∃ a : Strand (Glued p), a.run 0 = cuffCircle p i e t ∧ a.run 1 = cuffCircle p i e u ∧
      a.cost ≤ |u-t| ∧ ∀ x, ∃ z, a.run x = cuffCircle p i e z := by
  let r : unitInterval → ℝ := fun x => t + (u-t)*x.val
  let run : unitInterval → Glued p := fun x => cuffCircle p i e (r x)
  have h (x y : unitInterval) : dist (run x) (run y) ≤ |u-t| * dist x y := by
    refine (cuff_short p i e (r x) (r y)).trans ?_
    rw [show r x - r y = (u-t)*(x.val - y.val) by unfold r; ring,
      abs_mul,Subtype.dist_eq,Real.dist_eq]
  have cont : Continuous run := by
    apply LipschitzWith.continuous (K:=⟨|u-t|,abs_nonneg _⟩)
    exact LipschitzWith.of_dist_le_mul h
  refine ⟨⟨run,cont,|u-t|,abs_nonneg _,h⟩,?_,?_,le_rfl,fun x => ⟨(r x : ℝ),rfl⟩⟩
  · change cuffCircle p i e ((t + (u-t)*0:ℝ) : AddCircle (2 * width p i)) = _
    rw [mul_zero,add_zero]
  · change cuffCircle p i e ((t + (u-t)*1:ℝ) : AddCircle (2 * width p i)) = _
    rw [show t + (u-t)*1 = u by ring]

#print axioms cuff_short
#print axioms cuff_strand
end
end Klein.Hexagonal.KleinMap
