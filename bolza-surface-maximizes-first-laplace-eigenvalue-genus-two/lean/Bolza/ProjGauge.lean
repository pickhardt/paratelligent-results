import ProjRotate
import NineteenIsometry

/-! # Transport of the spectral resolution under a change of frame

The rotation can depend arbitrarily on the base point. At any one
point it is constant in the tangent variable. Thus it preserves the
Laplacian by the orthogonal trace identity and Green's formula by
the corresponding change of both gradients.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def rotateTangent (u : ℂ) (h : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u*z
  invFun z := u⁻¹*z
  left_inv z := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)) z
  right_inv z := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)) z
  map_add' := mul_add u
  map_smul' t z := by
    rw [RingHom.id_apply,Complex.real_smul,Complex.real_smul,mul_left_comm]
  norm_map' z := by change ‖u*z‖ = ‖z‖; rw [norm_mul,h,one_mul]

variable {X : Type} {p : X → ℂ → X} {a : X → ℂ} (ha : ∀ x, ‖a x‖ = 1)
    {f : X → ℝ}

theorem unturn_chart (x : X) :
    chart p f x = chart (turnCharts p a) f x ∘ (rotateTangent (a x) (ha x)).symm := by
  rw [rotated_chart]
  funext z
  change _ = chart p f x ((rotateTangent (a x) (ha x)) ((rotateTangent (a x) (ha x)).symm z))
  rw [LinearIsometryEquiv.apply_symm_apply]

include ha in
theorem unturn_c2 (h : C2 (turnCharts p a) f) : C2 p f ∧ lap p f = lap (turnCharts p a) f := by
  have k (x : X) := lap_frame (rotateTangent (a x) (ha x)).symm (h x)
  constructor
  · intro x
    rw [unturn_chart ha x]
    exact (k x).1
  · funext x
    unfold lap
    rw [unturn_chart ha x]
    exact (k x).2

theorem unturn_c1 {v : X → ℂ} (h : Tube.COne (Tube.scaled (turnCharts p a)) f v) :
    Tube.COne (Tube.scaled p) f (fun x => rotateTangent (a x) (ha x) (v x)) := by
  intro x
  let A := rotateTangent (a x) (ha x)
  let L := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffAt ℝ 1 (chart p f x) 0 ∧ HasFDerivAt (chart p f x) (innerSL ℝ (A (v x))) 0
  rw [unturn_chart ha x]
  have k : ContDiffAt ℝ 1 (chart (turnCharts p a) f x) (L 0) ∧
      HasFDerivAt (chart (turnCharts p a) f x) (innerSL ℝ (v x)) (L 0) := by
    rw [map_zero]; exact h x
  have e : innerSL ℝ (A (v x)) = (innerSL ℝ (v x)).comp L := by
    ext z
    exact A.inner_map_eq_flip (v x) z
  refine ⟨k.1.comp 0 L.contDiff.contDiffAt,?_⟩
  rw [e]
  exact k.2.comp 0 L.hasFDerivAt

theorem unturn_gradient (h : C2 (turnCharts p a) f) (x : X) :
    grad p f x = rotateTangent (a x) (ha x) (grad (turnCharts p a) f x) := by
  have u := (unturn_c2 ha h).1
  have eq := (u.cOne x).2.unique ((unturn_c1 ha h.cOne) x).2
  apply ext_inner_right ℝ
  intro z
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L z) eq

variable [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

include ha in
theorem Calculus.turned (d : Calculus μ p) : Calculus μ (turnCharts p a) where
  intrinsic f h := by
    obtain ⟨hf,hl⟩ := unturn_c2 ha h
    obtain ⟨u,v,w⟩ := d.intrinsic f hf
    rw [hl] at w
    simp only [unturn_gradient ha h,LinearIsometryEquiv.norm_map] at v
    exact ⟨u,v,w⟩
  green f h u v k := by
    obtain ⟨hf,hl⟩ := unturn_c2 ha h
    have g := d.green f hf u _ (unturn_c1 ha k)
    rw [hl] at g
    simp only [unturn_gradient ha h,LinearIsometryEquiv.inner_map_map] at g
    exact g

variable [BorelSpace X] [CompactSpace X]

def Resolution.turned (r : Resolution μ p) (ha : ∀ x, ‖a x‖ = 1) :
    Resolution μ (turnCharts p a) where
  calculus := r.calculus.turned ha
  b := r.b
  constant := r.constant
  lam := r.lam
  ordered := r.ordered
  φ := r.φ
  version := r.version
  smooth i := (r.smooth i).turned a
  eigen i x := by
    rw [← (unturn_c2 ha ((r.smooth i).turned a)).2]
    exact r.eigen i x

/-- A single Borel choice of frame preserves all eigenfunction
representatives, eigenvalues and the orthonormal basis. -/
theorem Resolution.in_measurable_frame (r : Resolution μ p) (c : Tube.Centered p)
    (m : ∀ x, Measurable (p x)) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => turnCharts p a x z) ∧
      ∃ s : Resolution μ (turnCharts p a), s.b = r.b ∧ s.lam = r.lam ∧ s.φ = r.φ := by
  obtain ⟨a,ha,ma⟩ := c.borel_rotation m
  refine ⟨a,ha,?_,r.turned ha,rfl,rfl,rfl⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact ma z hz

#print axioms Calculus.turned
#print axioms Resolution.in_measurable_frame
end
end Bolza.Quasi.Surface
