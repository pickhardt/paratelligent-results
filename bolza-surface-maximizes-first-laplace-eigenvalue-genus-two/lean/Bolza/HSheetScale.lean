import WStokesShift
import SeventeenDet
import SixteenTransfer
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof

/-! The area density in an arbitrary holomorphic disk coordinate.
The change of center at a point agrees as a germ with any centered
coordinate there. Its derivative supplies the hyperbolic metric factor. -/
namespace Bolza.Crossing.Sheet
open MeasureTheory Filter Topology Tube Metric Poincare Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    (c : Centered p) {x : X} {z : ℂ} {Z D : ℂ → ℂ}

theorem det_deriv (h : DifferentiableAt ℂ Z z) :
    |(fderiv ℝ Z z).det| = ‖deriv Z z‖^2 := by
  have e (v : ℂ) : fderiv ℝ Z z v = v * deriv Z z := by
    rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  rw [Tube.det_columns,e,e,one_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub,zero_add,neg_mul,sub_neg_eq_add,←sq]
  exact abs_of_nonneg (by positivity)

include c in
theorem germ_scale (hz : Z z ∈ ball (0:ℂ) 1) (dz : DifferentiableAt ℂ Z z)
    (dd : DifferentiableAt ℂ D z) (zero : D z = 0)
    (a : ∀ᶠ v in 𝓝 z, p (p x (Z z)) (D v) = p x (Z v)) :
    ‖deriv D z‖ = ‖deriv Z z‖ / (1 - ‖Z z‖^2) := by
  obtain ⟨r,hr,move⟩ := c.move x (Z z) hz
  obtain ⟨S,n,h⟩ := c.move.locally_injective c.op (p x (Z z)) 0 (mem_ball_self one_pos)
  have d := shift_diff hz r
  have t : Tendsto (shift (Z z) r ∘ Z) (𝓝 z) (𝓝 0) := by
    simpa only [shift_zero] using d.continuousAt.tendsto.comp dz.continuousAt.tendsto
  have u : Tendsto D (𝓝 z) (𝓝 0) := by simpa only [zero] using dd.continuousAt.tendsto
  have e : D =ᶠ[𝓝 z] shift (Z z) r ∘ Z := by
    filter_upwards [u n,t n,a,dz.continuousAt.eventually (isOpen_ball.eventually_mem hz)]
      with v hv hw eq nz
    exact h hv hw (eq.trans (move _ nz).symm)
  have hp : 0 ≤ 1-‖Z z‖^2 := sub_nonneg.mpr
    (pow_le_one₀ (norm_nonneg _) (by simpa [mem_ball] using (show ‖Z z‖ ≤ 1 from
      (show ‖Z z‖ < 1 by simpa [mem_ball] using hz).le)))
  have g : ‖gap (Z z)‖ = 1-‖Z z‖^2 := by
    have eq : gap (Z z) = ((1-‖Z z‖^2:ℝ) : ℂ) := by
      simp [gap,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  rw [e.deriv_eq,deriv_comp z d dz,deriv_shift hz,norm_mul,norm_div,hr,g]
  ring

include c in
theorem area_scale (hz : Z z ∈ ball (0:ℂ) 1) (dz : DifferentiableAt ℂ Z z)
    (dd : DifferentiableAt ℂ D z) (zero : D z = 0) (nd : deriv D z ≠ 0)
    (a : ∀ᶠ v in 𝓝 z, p (p x (Z z)) (D v) = p x (Z v)) :
    ENNReal.ofReal (1 / (4 * π * ‖(2 * deriv D z)⁻¹‖^2)) =
      ENNReal.ofReal |(fderiv ℝ Z z).det| * ENNReal.ofReal (Disk.den (Z z)) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _),det_deriv dz,norm_inv,norm_mul,Complex.norm_ofNat]
  have h := germ_scale c hz dz dd zero a
  have n := norm_ne_zero_iff.mpr nd
  have hp : 1-‖Z z‖^2 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (show ‖Z z‖ < 1 by simpa [mem_ball] using hz)
      (by decide : (2:ℕ) ≠ 0))).ne'
  congr 1
  rw [Disk.den,← (eq_div_iff hp).mp h]
  field_simp
  ring

theorem glue {A : Type} [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A]
    {μ ν : Measure A} (G : Set A) (am : ∀ᵐ x ∂μ, x ∈ G) (an : ∀ᵐ x ∂ν, x ∈ G)
    (eq : ∀ x ∈ G, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ μ.restrict U = ν.restrict U) : μ = ν := by
  choose U h o e using fun x : G => eq x x.property
  obtain ⟨s,hs,b⟩ := eq_open_union_countable U h
  have cover : G ⊆ ⋃ i ∈ s, U i := by
    rw [b]
    exact fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,o ⟨x,hx⟩⟩
  have r := (Measure.restrict_biUnion_congr (μ:=μ) (ν:=ν) (t:=U) hs).mpr (fun i _ => e i)
  rw [Measure.restrict_eq_self_of_ae_mem (am.mono (fun _ hx => cover hx)),
      Measure.restrict_eq_self_of_ae_mem (an.mono (fun _ hx => cover hx))] at r
  exact r

#print axioms area_scale
#print axioms glue
end
end Bolza.Crossing.Sheet
