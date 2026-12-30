import EighteenPolynomial
import EighteenBranchChain
import FifteenCurve

/-! # The Schwarzian and covariant jets on the same curve

At a regular affine point, Z is a uniformizing coordinate and y is the
chosen branch of the square root. Both the projective connection and all
the local jets are computed from this single germ. -/
namespace Bolza.Crossing
open MeasureTheory Filter Topology ChartTensor
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

variable {Y : Geo.Quintic} {ν : Measure Y.Curve}
    {P : JetPair ν} {A : Frame} {t : Y.Curve → ℂ} {S : ℂ → ℂ}

def AffineGerms {Y : Geo.Quintic} {ν : Measure Y.Curve} (P : JetPair ν)
    (A : Frame) (t : Y.Curve → ℂ) (S : ℂ → ℂ) : Prop :=
  ∀ z w : ℂ, w^2 = Y.f z → w ≠ 0 →
    ∃ Z y : ℂ → ℂ, AnalyticAt ℂ Z z ∧ deriv Z z ≠ 0 ∧ AnalyticAt ℂ y z ∧
      y z = w ∧ (∀ᶠ q in 𝓝 z, y q^2 = Y.f q) ∧
      (∀ᶠ q in 𝓝 z, S q = Projective.schwarz Z q) ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
        t (Y.aff (z,w))^(r+1) * reframe A (quinticJets (Projective.connection Z) y) α r z

namespace AffineGerms
variable (g : AffineGerms P A t S)
include g

theorem jets (z w : ℂ) (e : w^2 = Y.f z) (n : w ≠ 0) :
    ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
    ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
      t (Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z := by
  obtain ⟨Z,y,_,_,hy,hw,_,_,j⟩ := g z w e n
  exact ⟨Projective.connection Z,y,hy,hw,j⟩

theorem smooth (z : ℂ) (h : Y.f z ≠ 0) : DifferentiableAt ℂ S z := by
  let w := Y.f z ^ (1/2:ℂ)
  have e : w^2 = Y.f z := by
    unfold w
    rw [← Complex.cpow_nat_mul,show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,
      Complex.cpow_one]
  have n : w ≠ 0 := fun l => h (by rw [← e,l]; norm_num)
  obtain ⟨Z,_,hz,dz,_,_,_,a,_⟩ := g z w e n
  have b := Projective.connection_analytic hz dz
  have c : DifferentiableAt ℂ (Projective.schwarz Z) z :=
    b.deriv.differentiableAt.sub ((b.differentiableAt.pow 2).div_const _)
  exact c.congr_of_eventuallyEq a

theorem interpolate (charts : Projective.BranchCharts S Y.f) :
    ∃ T : Polynomial ℂ, T.natDegree ≤ 8 ∧ T.coeff 8 = 3/8 ∧
      (∀ z, Y.f z = 0 → T.eval z = (3/8:ℂ)*(deriv Y.f z)^2) ∧ LocalJets P A T := by
  have d : Differentiable ℂ Y.f := by
    obtain ⟨a,b,c,l,e,h⟩ := Y.monic
    rw [show Y.f = _ from funext h]
    fun_prop
  obtain ⟨T,de,co,values,reg⟩ := Projective.polynomial d Y.monic Y.simple g.smooth
    charts.finite charts.infty
  refine ⟨T,de,co,values,?_⟩
  intro z w hw nz
  obtain ⟨Z,y,hz,dz,hy,eq,br,sw,j⟩ := g z w hw nz
  refine ⟨Projective.connection Z,y,t (Y.aff (z,w)),eq,Projective.connection_analytic hz dz,
    hy,br,?_,j⟩
  have n : Y.f z ≠ 0 := by rw [← hw]; exact pow_ne_zero _ nz
  filter_upwards [sw,(d z).continuousAt.eventually_ne n] with q h hq
  rw [reg q hq,h]
  rfl

#print axioms interpolate
end AffineGerms
end
end Bolza.Crossing
