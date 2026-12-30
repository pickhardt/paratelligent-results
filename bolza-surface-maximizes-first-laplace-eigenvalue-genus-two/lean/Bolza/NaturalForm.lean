import NaturalBase

/-! Pullback by composing target primitives with a smooth map. -/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology Quintic
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1300000

variable {q : Quintic} {g : ℂ → ℂ} (A : Potentials q g)
    (f : base.Curve ≃ₜ q.Curve)

def image (p : Point) : q.Curve := f (basePoint.symm p)
def paramX (p : Point) : ℂ → q.Curve := image f ∘ LocalX.chart p

theorem paramX_center (p : Point) (hp : P (abscissa p) ≠ 0) :
    paramX f p (abscissa p) = image f p := by
  rw [paramX, Function.comp_apply, LocalX.center _ hp]

theorem paramX_smooth (sm : SmoothMap q f) (p : Point) (hp : P (abscissa p) ≠ 0) :
    Param (paramX f p) (abscissa p) :=
  sm ⟨false, abscissa p, id, LocalX.root p, analyticAt_id, LocalX.analytic p hp,
    Eventually.of_forall (LocalX.equation p hp)⟩

namespace Potentials
def X (p : Point) : ℂ → ℂ := A.F (image f p) ∘ paramX f p

def form (ρ : Point → ℝ) : TangentForm :=
  fun p v => fderiv ℝ (A.X f p) (abscissa p) (v / (Real.sqrt (ρ p) : ℂ))

theorem X_diff (sm : SmoothMap q f) (p : Point) (hp : P (abscissa p) ≠ 0) :
    DifferentiableAt ℝ (A.X f p) (abscissa p) := by
  have h := A.smooth _ _ (paramX_smooth f sm p hp)
  rw [paramX_center f p hp] at h
  exact h.differentiableAt (by simp)

theorem form_eq (sm : SmoothMap q f) (ρ : Point → ℝ)
    (p : Point) (hp : P (abscissa p) ≠ 0)
    (z : {p : ℂ × ℂ // p.2^2 = q.f p.1}) (hz : z.val.2 ≠ 0) (e : image f p = some z)
    (v : ℂ) : A.form f ρ p v = g z.val.1 / z.val.2 * push ρ q f p v := by
  obtain ⟨Φ,hΦ,hx⟩ := A.regular z hz
  have param := paramX_smooth f sm p hp
  have e' := (paramX_center f p hp).trans e
  have diff := param.differentiable (by rw [e']; simp)
  have dx : HasDerivAt Φ (g z.val.1 / z.val.2) ((q.xCoord ∘ paramX f p) (abscissa p)) := by
    rw [Function.comp_apply,e']; exact hΦ
  have eX : A.X f p =ᶠ[𝓝 (abscissa p)] Φ ∘ q.xCoord ∘ paramX f p := by
    rw [X,e]; exact hx _ _ param e'
  have h := (dx.hasFDerivAt.restrictScalars ℝ).comp _ diff.hasFDerivAt
  rw [form,eX.fderiv_eq,h.fderiv]
  exact mul_comm _ _

end Potentials
#print axioms Potentials.form_eq
end
end Bolza.Geo.Natural
