import GAreaLaws
import GChartNorm
import HBlendChain

/-! # The Codazzi equation in an unscaled Poincaré disk

At a moving center the symmetric derivative condition says the
holomorphic derivative of the coefficient vanishes. Differentiating
the transition law at that center supplies the connection term. -/
namespace Bolza.Quasi.Surface.Curv
open Poincare Poincare.Center Complex Metric Filter Topology Tube
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
  {b : X → ℂ} {z w : ℂ}

private theorem center_ne (x : X) (hz : z ∈ ball (0:ℂ) 1) :
    deriv (transition c x z) z ≠ 0 := by
  rw [transition,deriv_shift hz]
  exact div_ne_zero (norm_ne_zero_iff.mp ((unit c x hz).trans_ne one_ne_zero))
    (gap_ne (by simpa using hz))

private theorem center_tensor (b : X → ℂ) (x : X) (hz : z ∈ ball (0:ℂ) 1) :
    deriv (transition c x z) z * localCoefficient c b x z =
      conj (deriv (transition c x z) z) * b (p x z) := by
  have t : phase c x z ≠ 0 := norm_ne_zero_iff.mp ((unit c x hz).trans_ne one_ne_zero)
  have h : conj (gap z) = gap z := by simp [gap,mul_conj]
  rw [transition,deriv_shift hz,localCoefficient,square,map_div₀,h,
    ← Complex.inv_eq_conj (unit c x hz),div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  field_simp
  ring

theorem coefficient_change (b : X → ℂ) (x : X) (hz : z ∈ ball (0:ℂ) 1)
    (hw : w ∈ ball (0:ℂ) 1) :
    deriv (transition c x z) w * localCoefficient c b x w =
      conj (deriv (transition c x z) w) *
        localCoefficient c b (p x z) (transition c x z w) := by
  have hu : transition c x z w ∈ ball (0:ℂ) 1 := shift_ball hz (unit c x hz) hw
  apply mul_left_cancel₀ (center_ne c (p x z) hu)
  rw [← mul_assoc,← transition_chain c x hz hw,center_tensor c b x hw,
    transition_chain c x hz hw,map_mul,mul_left_comm _ (conj _),
    center_tensor c b (p x z) hu, change c x hz hw]
  ring

private theorem centered_hol (symm : Codazzi c b) (x : X) :
    D (-I) (localCoefficient c b x) 0 = 0 := by
  have h := symm x I 1
  rw [star_one,mul_one,Complex.star_def,conj_I] at h
  rw [D,h,mul_comm _ (-I),← mul_assoc,neg_mul_neg,I_mul_I]
  ring

private theorem hol_conj {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f z) :
    D (-I) (fun w => conj (f w)) z = 0 := by
  refine Eq.trans (b:=conj (D I f z)) ?_ (by rw [bar_hol hf,map_zero])
  change D (-I) (conjCLE ∘ f) z = _
  unfold D
  rw [fderiv_comp z conjCLE.differentiableAt (hf.restrictScalars ℝ),conjCLE.fderiv]
  change (conj (fderiv ℝ f z 1) + -I * conj (fderiv ℝ f z I)) * (1/2) = _
  simp [map_ofNat]

theorem codazzi_disk (reg : FrameRegular c b) (symm : Codazzi c b) (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ (localCoefficient c b x) z ∧
      D (-I) (localCoefficient c b x) z = -connection z * localCoefficient c b x z := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos,(reg x).2.eventually (by norm_num)] with z hz df
  have hf := df.differentiableAt (by norm_num)
  refine ⟨hf,?_⟩
  let u := transition c x z
  let g := localCoefficient c b (p x z)
  have a : u z = 0 := shift_zero _ _
  have j : DifferentiableAt ℝ g (u z) := by
    rw [a]
    exact (reg _).2.differentiableAt (by norm_num)
  have t : DifferentiableAt ℂ u z := transition_diff c x hz hz
  have h : HasDerivAt (deriv u) (connection z * deriv u z) z := shift_two hz _
  have m := h.differentiableAt
  have dc : DifferentiableAt ℝ (fun w => conj (deriv u w)) z :=
    conjCLE.differentiableAt.comp z (m.restrictScalars ℝ)
  have law : (fun w => deriv u w * localCoefficient c b x w) =ᶠ[𝓝 z]
      fun w => conj (deriv u w) * (g ∘ u) w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact coefficient_change c b x hz hw
  have e : D (-I) (fun w => deriv u w * localCoefficient c b x w) z =
      D (-I) (fun w => conj (deriv u w) * (g ∘ u) w) z := by
    unfold D
    rw [law.fderiv_eq]
  have v : D (-I) g 0 = 0 := centered_hol c symm _
  rw [D_mul _ (m.restrictScalars ℝ) hf,D_mul _ dc (j.comp z (t.restrictScalars ℝ)),
    hol_hol m,h.deriv,hol_conj m,chain_hol t j,a,v] at e
  apply mul_left_cancel₀ (center_ne c x hz)
  change deriv u z * _ = deriv u z * _
  linear_combination e

#print axioms coefficient_change
#print axioms codazzi_disk
end
end Bolza.Quasi.Surface.Curv
