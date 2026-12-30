import WChange
import SeventeenShortest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Signs of the positive Laplacian at extrema

Restrict a centered test function to a real line. At a minimum, a
negative second derivative would make the first derivative negative
on a short interval to the right, contradicting the mean value theorem.
Apply this to the two coordinate axes and take the negative trace. -/
namespace Bolza.Quasi.Surface
open Filter Topology Set Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000

private theorem line_min {F G : ℝ → ℝ} {H : ℝ} (h : ∀ t, F 0 ≤ F t)
    (hF : ∀ᶠ t in 𝓝 0, HasDerivAt F (G t) t) (hG : HasDerivAt G H 0) : 0 ≤ H := by
  have z : G 0 = 0 := hF.self_of_nhds.deriv.symm.trans
    (IsLocalMin.deriv_eq_zero (show IsLocalMin F 0 from Eventually.of_forall h))
  by_contra! hn
  have neg : ∀ᶠ t in 𝓝[>] (0:ℝ), G t < 0 := by
    filter_upwards [hG.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),self_mem_nhdsWithin]
      with t ht pos
    change t⁻¹ • (G (0+t) - G 0) < 0 at ht
    rw [zero_add,z,sub_zero,smul_eq_mul] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt pos))
  obtain ⟨u,hu,k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hF.filter_mono nhdsWithin_le_nhds).and neg)
  have cont : ContinuousOn F (Icc 0 u) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with e | lt
    · subst t
      exact hF.self_of_nhds.continuousAt.continuousWithinAt
    · exact (k ⟨lt,ht.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F G hu cont
    (fun _ h => (k (Ioo_subset_Ioc_self h)).1)
  have lt := (k (Ioo_subset_Ioc_self ht)).2
  exact (not_le_of_gt lt) (e.symm ▸ div_nonneg (sub_nonneg.mpr (h u)) (sub_nonneg.mpr (le_of_lt hu)))

private theorem positive_second {F : ℂ → ℝ} (hf : ContDiffAt ℝ 2 F 0)
    (h : ∀ z, F 0 ≤ F z) (v : ℂ) : 0 ≤ dir v (dir v F) 0 := by
  have line (t : ℝ) : HasDerivAt (fun a : ℝ => a • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  apply line_min (F:=fun t => F (t • v)) (G:=fun t => dir v F (t • v))
  · intro t
    rw [zero_smul]
    exact h _
  · have lim : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using (line 0).continuousAt.tendsto
    filter_upwards [lim.eventually (hf.eventually (by norm_num))] with t d
    exact (d.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line t)
  · have a : DifferentiableAt ℝ (dir v F) ((0:ℝ) • v) := by
      rw [zero_smul]
      exact dir_diff v hf
    simpa only [zero_smul,Function.comp_def,dir] using a.hasFDerivAt.comp_hasDerivAt 0 (line 0)

variable {X : Type} {p r : X → ℂ → X} {f : X → ℝ}

theorem lap_min (hc : ∀ x, Tube.scaled p x 0 = x) (hf : C2 p f)
    (x : X) (h : ∀ y, f x ≤ f y) : lap p f x ≤ 0 := by
  have m : ∀ z, chart p f x 0 ≤ chart p f x z := by
    intro z
    rw [chart,hc]
    exact h _
  exact neg_nonpos.mpr (add_nonneg (positive_second (hf x) m 1) (positive_second (hf x) m Complex.I))

theorem lap_max (hc : ∀ x, Tube.scaled p x 0 = x) (hf : C2 p f)
    (x : X) (h : ∀ y, f y ≤ f x) : 0 ≤ lap p f x := by
  have d : C2 p (fun y => -f y) := fun y => (hf y).neg
  have a := lap_min hc d x (fun y => neg_le_neg (h y))
  have e (F : ℂ → ℝ) (v : ℂ) : dir v (fun z => -F z) = fun z => - dir v F z := by
    funext z
    rw [dir,fderiv_neg]
    rfl
  change -(dir 1 (dir 1 (fun z => -chart p f x z)) 0 +
    dir Complex.I (dir Complex.I (fun z => -chart p f x z)) 0) ≤ 0 at a
  simp only [e,← neg_add,neg_neg] at a
  exact neg_nonneg.mpr a

theorem Change.center_scaled [TopologicalSpace X] {b : X → ℂ} (a : Change p r b f)
    (c : Tube.Centered p) (x : X) : Tube.scaled r x 0 = x := by
  have e : Tube.scaled r x (a.forward x 0) = Tube.scaled p x 0 := (a.push x).eq_of_nhds
  rw [a.origin] at e
  exact e.trans (by rw [Tube.scaled,zero_div,c.center])

#print axioms lap_min
#print axioms lap_max
#print axioms Change.center_scaled
end
end Bolza.Quasi.Surface
