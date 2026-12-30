import EWinding
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Bound the length of a three-strand loop by the sum of its Lipschitz constants.
Here length is total metric variation, defined by a supremum over partitions. -/
namespace Klein.Hexagonal.KleinMap
open Set
open scoped unitInterval ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {Y : Type} [MetricSpace Y]

/-- Concatenation has length at most the sum of the lengths of its pieces. -/
theorem variation_trans_le {x y z : Y} (p : Path x y) (q : Path y z) :
    eVariationOn (p.trans q) univ ≤ eVariationOn p univ + eVariationOn q univ := by
  let h : I := ⟨1/2, by constructor <;> norm_num⟩
  let a := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))
  let b := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)
  have am : Monotone a := by
    intro s t st
    apply monotone_projIcc
    exact mul_le_mul_of_nonneg_left st (by norm_num)
  have bm : Monotone b := by
    intro s t st
    apply monotone_projIcc
    change (s : ℝ) ≤ (t : ℝ) at st
    linarith
  have left : EqOn (p.trans q) (p ∘ a) (Iic h) := by
    intro t ht
    change (t : ℝ) ≤ 1/2 at ht
    have hm : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [t.property.1]
    rw [Path.trans_apply, dif_pos ht, Function.comp_apply]
    dsimp only [a]
    rw [projIcc_of_mem zero_le_one hm]
  have right : EqOn (p.trans q) (q ∘ b) (Ici h) := by
    intro t ht
    change 1/2 ≤ (t : ℝ) at ht
    have hm : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [t.property.2]
    rw [Path.trans_apply, Function.comp_apply]
    dsimp only [b]
    rw [projIcc_of_mem zero_le_one hm]
    split
    · rename_i hl
      have r0 : (⟨2 * (t : ℝ) - 1, hm⟩ : I) = 0 := by
        apply Subtype.ext
        change 2 * (t : ℝ) - 1 = 0
        linarith
      rw [r0, q.source]
      refine Eq.trans ?_ p.target
      apply congrArg p
      apply Subtype.ext
      change 2 * (t : ℝ) = 1
      linarith
    · rfl
  have cut := eVariationOn.union (p.trans q) (isGreatest_Iic (a := h)) isLeast_Ici
  rw [Iic_union_Ici] at cut
  rw [cut, eVariationOn.eq_of_eqOn left, eVariationOn.eq_of_eqOn right]
  exact add_le_add
    (eVariationOn.comp_le_of_monotoneOn p a (am.monotoneOn _) (fun _ _ => mem_univ _))
    (eVariationOn.comp_le_of_monotoneOn q b (bm.monotoneOn _) (fun _ _ => mem_univ _))

theorem Strand.variation_le (a : Strand Y) {y : Y} (e : a.run 1 = y) :
    eVariationOn (a.toPath e) univ ≤ ENNReal.ofReal a.cost := by
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  change (∑ i ∈ Finset.range n, edist (a.run (u (i+1))) (a.run (u i))) ≤ _
  simp only [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ Finset.range n, a.cost * ((u (i+1) : ℝ) - (u i : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (u i : ℝ) ≤ (u (i+1) : ℝ) := hu (Nat.le_succ i)
        simpa only [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi)] using
          a.short (u (i+1)) (u i)
    _ = a.cost * ((u n : ℝ) - (u 0 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i : ℝ))]
    _ ≤ a.cost := mul_le_of_le_one_right a.nonneg (by
      linarith [(u n).property.2, (u 0).property.1])

theorem variation_loop₃_le (a b c : Strand Y) (e : a.run 1 = b.run 0)
    (f : b.run 1 = c.run 0) (g : c.run 1 = a.run 0) :
    eVariationOn (loop₃ a b c e f g) univ ≤ ENNReal.ofReal (a.cost + b.cost + c.cost) := by
  rw [ENNReal.ofReal_add (add_nonneg a.nonneg b.nonneg) c.nonneg,
    ENNReal.ofReal_add a.nonneg b.nonneg]
  exact (variation_trans_le _ _).trans (add_le_add
    ((variation_trans_le _ _).trans (add_le_add (a.variation_le e) (b.variation_le f)))
    (c.variation_le g))

/-- Standard length formulation of a systolic lower bound. -/
def SystolicBound (Y : Type) [MetricSpace Y] (L : ℝ) : Prop :=
  ∀ (x : Y) (p : Path x x), ¬ p.Homotopic (.refl x) →
    ENNReal.ofReal L ≤ eVariationOn p univ

theorem SystolicBound.nonNull {L : ℝ} (h : SystolicBound Y L) : NonNullBound Y L := by
  intro a b c e f g hp
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg a.nonneg b.nonneg) c.nonneg)).mp
  exact (h _ _ hp).trans (variation_loop₃_le a b c e f g)

theorem SystolicBound.winding {L : ℝ} (h : SystolicBound Y L) : WindingBound Y L :=
  h.nonNull.winding

end
end Klein.Hexagonal.KleinMap
