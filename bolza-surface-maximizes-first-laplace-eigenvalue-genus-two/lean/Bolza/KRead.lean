import GRead
import KPreCharts

/-! # Read the analytic equation before applying the inverse function theorem

This direction only requires forward derivatives. The two factors of
two cancel in the derivative when we change the disk radius convention.
-/
namespace Bolza.Quasi.Surface.ForwardCharts
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {X : Type} {p r : X → ℂ → X} (a : ForwardCharts p r)

def unit (x : X) (z : ℂ) := 2 * a.forward x (z/2)

theorem unit_zero (x : X) : a.unit x 0 = 0 := by simp [unit,a.origin]

theorem unit_push (x : X) :
    (fun z => Tube.scaled r x (a.unit x z)) =ᶠ[𝓝 0] Tube.scaled p x := by
  have t : Tendsto (fun z : ℂ => z/2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z/2) by fun_prop).tendsto 0
  filter_upwards [t.eventually (a.push x)] with z hz
  rw [Tube.scaled,unit,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact hz

theorem unit_derivative (x : X) : HasFDerivAt (a.unit x) (a.jacobian x) 0 := by
  let S := (2:ℝ) • ContinuousLinearMap.id ℝ ℂ
  let T := (2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have e : a.unit x = S ∘ a.forward x ∘ T := by
    funext z
    simp [unit,S,T,Complex.real_smul,div_eq_mul_inv,mul_comm]
  have h : HasFDerivAt (a.forward x) (a.jacobian x) (T 0) := by rw [map_zero]; exact a.derivative _
  have t := S.hasFDerivAt.comp 0 (h.comp 0 T.hasFDerivAt)
  have k : S.comp ((a.jacobian x).comp T) = a.jacobian x := by
    ext z
    change (2:ℝ) • a.jacobian x ((2:ℝ)⁻¹ • z) = _
    rw [map_smul,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rwa [k,← e] at t
end
end Bolza.Quasi.Surface.ForwardCharts

namespace Bolza.Geo.MonicFrames
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Filter Topology Quasi.Surface
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

private theorem chart_derivative {H G F f : ℂ → ℂ} {J : ℂ →L[ℝ] ℂ} {t : ℂ}
    (h : HasDerivAt H t 0) (a : F 0 = 0) (b : HasFDerivAt F J 0)
    (u : AnalyticAt ℂ f 0) (v : deriv f 0 ≠ 0)
    (e : H ∘ F =ᶠ[𝓝 0] G ∘ f) (z : ℂ) :
    J z * t = fderiv ℝ G (f 0) (z * deriv f 0) := by
  have ht : HasDerivAt H t (F 0) := by rw [a]; exact h
  have left := ((ht.hasFDerivAt.restrictScalars ℝ).comp 0 b).congr_of_eventuallyEq e.symm
  obtain ⟨g,an,hg,right⟩ := DiskCharts.invert_parameter u v
  have kd : DifferentiableAt ℝ (G ∘ f) (g (f 0)) := by rw [hg]; exact left.differentiableAt
  have gd : DifferentiableAt ℝ G (f 0) := by
    apply (kd.comp (f 0) (an.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq
    filter_upwards [right] with x hx
    exact congrArg G hx.symm
  have eq := left.unique (gd.hasFDerivAt.comp 0
    (u.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ))
  exact congrArg (fun M : ℂ →L[ℝ] ℂ => M z) eq

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {μ : Measure X} {ρ : Point → ℝ}

variable {r : X → ℂ → X} {δ : MonicDisks ρ}
    (k : MonicFrames c μ δ) (a : ProductMetric ρ)
    {Y : Quintic} (φ : Quintic.base.Curve ≃ₜ Y.Curve)

def ReadsForward (D : ForwardCharts p r) : Prop :=
  ∀ᵐ x ∂μ, ∃ j : ℂ, ∀ z, D.jacobian x z =
    j * push ρ Y φ (k.point x) (k.w x * z)

theorem forward_jacobian (D : ForwardCharts p r) (read : k.ReadsForward φ D)
    (h : a.Q) (small : ∀ x, ‖a.quadratic.bel h x‖ < 1)
    (real : Realizes ρ (a.quadratic.bel h) Y φ) {b : X → ℂ}
    (eq : b =ᵐ[μ] k.rotated a h) :
    ∀ᵐ x ∂μ, ∀ z, D.jacobian x z = ChartNorm.principal (D.jacobian x) * (z + b x * star z) := by
  filter_upwards [read,eq,k.measure.quasiMeasurePreserving.ae real.2] with x readx hbx hd
  obtain ⟨j,rel⟩ := readx
  intro z
  rw [hbx]
  exact bel_factor_frame (D.jacobian x) (a.quadratic.bel h (k.point x)) j (k.w x)
    (push ρ Y φ (k.point x)) (small _) (k.unit x) rel hd z

theorem reads_forward (m : HyperbolicData ρ) (k : MonicFrames c μ m.disks)
    (j : X ≃ₜ Quintic.base.Curve) (points : ∀ x, k.point x = Quintic.basePoint (j x))
    {Y : Quintic} (φ : Quintic.base.Curve ≃ₜ Y.Curve)
    {Z : Type} [TopologicalSpace Z] (η : Y.Curve ≃ₜ Z) {u : Z → ℂ → Z}
    (D : ForwardCharts p (transported ((j.trans φ).trans η) u))
    (target : ∀ᵐ x ∂μ, ∃ t : ℂ, t ≠ 0 ∧
      HasDerivAt (fun z => Y.xCoord (η.symm (Tube.scaled u (η (φ (j x))) z))) t 0) :
    k.ReadsForward φ D := by
  filter_upwards [target,k.measure.quasiMeasurePreserving.ae (regular_ae ρ)] with x ht hx
  obtain ⟨t,ne,td⟩ := ht
  obtain ⟨f,u₀,h₀,hf,hw,local_eq⟩ := source_parameter m k x hx
  let H := fun z => Y.xCoord (η.symm (Tube.scaled u (η (φ (j x))) z))
  let G := fun z => Y.xCoord (φ (Quintic.basePoint.symm (LocalX.chart (k.point x) z)))
  have e : H ∘ D.unit x =ᶠ[𝓝 0] G ∘ f := by
    filter_upwards [D.unit_push x,local_eq] with z h y
    change j.symm (φ.symm (η.symm (Tube.scaled u (η (φ (j x))) (D.unit x z)))) =
      Tube.scaled p x z at h
    change _ = Y.xCoord (φ (Quintic.basePoint.symm (LocalX.chart (k.point x) (f z))))
    rw [← y,points,Quintic.basePoint.symm_apply_apply,← h,j.apply_symm_apply,φ.apply_symm_apply]
    rfl
  refine ⟨t⁻¹,fun z => ?_⟩
  have d := chart_derivative td (D.unit_zero x) (D.unit_derivative x) u₀ hf e z
  have s : (Real.sqrt (ρ (k.point x)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.positive _)).ne'
  rw [h₀] at d
  rw [push,hw,mul_assoc,mul_div_cancel_left₀ _ s,mul_comm (deriv f 0)]
  change D.jacobian x z = t⁻¹ * fderiv ℝ G (abscissa (k.point x)) (z * deriv f 0)
  rw [← d,mul_comm (D.jacobian x z),inv_mul_cancel_left₀ ne]

#print axioms reads_forward
end
end Bolza.Geo.MonicFrames
