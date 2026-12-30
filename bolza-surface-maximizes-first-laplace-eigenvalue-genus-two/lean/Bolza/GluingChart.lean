import GluingWeights
import GluingIntegral
import RadialGlue

/-! From chartwise data to the two inequalities in the heat argument.
The two derivative discrepancies act on tangent vectors. A choice of
orthonormal coordinates identifies a tangent plane with the complex plane.
The field itself takes values in an arbitrary real normed space. -/
namespace Bolza.Gluing
open MeasureTheory Radial
noncomputable section
set_option maxHeartbeats 1600000

structure Patch (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : Family) (D G : ℝ) where
  c : Radial.Chart
  j : Jet
  grad : ‖j.u‖ + ‖j.v‖ ≤ rawG c.q + rawG c.r
  lap : |j.l| + |j.m| ≤ rawL c.q + rawL c.r
  base : V
  dq : V
  dr : V
  eq₀ : ‖dq‖ ≤ |D|
  er₀ : ‖dr‖ ≤ |D|
  gq : ℂ → V
  gr : ℂ → V
  eq₁ : ∀ w, ‖gq w‖ ≤ ‖w‖ * |G|
  er₁ : ∀ w, ‖gr w‖ ≤ ‖w‖ * |G|
  p₀ : V
  q₀ : V
  r₀ : V
  hp : ‖p₀‖ ≤ t.error c.p
  hq : ‖q₀‖ ≤ t.error c.q
  hr : ‖r₀‖ ≤ t.error c.r

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {t : Family} {D G : ℝ}
namespace Patch
variable (p : Patch V t D G)

def delta := p.c.inv • (weight p.c.q • p.dq + weight p.c.r • p.dr)
def glued := p.base + p.delta
def avg := p.c.inv • (p.p₀ + weight p.c.q • p.q₀ + weight p.c.r • p.r₀)
def residual :=
  p.avg + (p.j.lapL p.c.inv (weight p.c.q) • p.dq +
    p.j.lapR p.c.inv (weight p.c.r) • p.dr) -
  (2:ℝ) • (p.gq (p.j.left p.c.inv (weight p.c.q)) +
    p.gr (p.j.right p.c.inv (weight p.c.r)))

theorem value : ‖p.base‖ ≤ ‖p.glued‖ + |D| := by
  have e : ‖p.delta‖ ≤ |D| :=
    shift (raw _ p.c.hq).1 (raw _ p.c.hr).1 p.eq₀ p.er₀
  have a := norm_sub_le p.glued p.delta
  rw [show p.glued - p.delta = p.base from add_sub_cancel_right _ _] at a
  exact a.trans (add_le_add le_rfl e)

theorem bound : ‖p.residual‖ ≤ p.c.estimate t D G := by
  have hq := (raw _ p.c.hq).1
  have hr := (raw _ p.c.hr).1
  have hi : 0 ≤ p.c.inv := by unfold Radial.Chart.inv Radial.Chart.total; positivity
  obtain ⟨a,b⟩ := p.j.costs hi hq hr p.grad p.lap
  have e : ‖p.avg‖ ≤ p.c.blend t := weighted hi hq hr p.hp p.hq p.hr
  refine deviation e p.eq₀ p.er₀ b ?_
  refine (add_le_add (p.eq₁ _) (p.er₁ _)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
end Patch

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Two scalar Gram identities for the vector norm give the lower
estimate, including the exact loss used by Modes.glued. -/
theorem lower (p : X → Patch V t D G) (area : μ.real Set.univ = 4*Real.pi)
    {A B d : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ B)
    (hf : Integrable (fun x => ‖(p x).base‖ ^ 2) μ)
    (hg : Integrable (fun x => ‖(p x).glued‖ ^ 2) μ)
    (gf : (∫ x, ‖(p x).base‖ ^ 2 ∂μ) = d * A^2)
    (gg : (∫ x, ‖(p x).glued‖ ^ 2 ∂μ) = d * B^2) :
    A - Real.sqrt (4*Real.pi)*|D| ≤ B := by
  rw [← area]
  exact norm_loss (f:=fun x => ‖(p x).base‖) (g:=fun x => ‖(p x).glued‖)
    hd hb hf hg gf gg (fun _ => norm_nonneg _) (fun x => (p x).value)

/-- The residual Gram identity gives the chart witness used by
Modes.chart. The conclusion is quantified over actual charts. -/
theorem upper (p : X → Patch V t D G) (area : μ.real Set.univ = 4*Real.pi)
    {d R s : ℝ} (hs : 0 ≤ s)
    (hf : Integrable (fun x => ‖(p x).residual‖ ^ 2) μ)
    (gram : d * R = (∫ x, ‖(p x).residual‖ ^ 2 ∂μ) * s) :
    ∃ c : Radial.Chart, d * R ≤ 4*Real.pi*(c.estimate t D G)^2 * s := by
  have a : 0 < μ.real Set.univ := area.symm ▸ (show 0 < 4*Real.pi by positivity)
  obtain ⟨x,h⟩ := mean_witness a hf
  rw [area] at h
  refine ⟨(p x).c,?_⟩
  rw [gram]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (p x).bound 2) (by positivity))) hs
end
#print axioms Patch.bound
#print axioms lower
#print axioms upper
end
end Bolza.Gluing
