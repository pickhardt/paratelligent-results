import DiskMetric
import IChartQuintic

/-! # The affine area density read at a disk center

The first component of a regular affine disk has derivative equal to
the specified velocity. At a finite nonbranch point the sheet scale is
half of that velocity, so the hyperbolic density is its inverse square.
-/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {Y : Quintic}

def pointEquiv (e : Y = Quintic.base) : Y.Curve ≃ Point := by
  subst Y
  exact basePoint

theorem affine (e : Y = Quintic.base) (y : Y.Curve) :
    abscissa (pointEquiv e y) = Forward.abscissa y := by
  subst Y
  cases y <;> rfl

theorem forward (e : Y = Quintic.base) {p : Y.Curve → ℂ → Y.Curve}
    (v : Y.Curve → ℂ → ℂ)
    (chart : ∀ x, Front (pointEquiv e ∘ p x) (v x) 0 ∨ Back (pointEquiv e ∘ p x) (v x) 0) :
    Forward Y p := by
  subst Y
  intro x
  rcases chart x with ⟨u,w,a,b,k⟩|⟨u,w,a,b,n,k⟩
  · left
    refine ⟨u,w,a,b,k.mono (fun _ h => h.1),?_⟩
    filter_upwards [k] with z hz
    exact basePoint.injective hz.2.1
  · right
    refine ⟨u,w,a,b,n,k.mono (fun _ h => h.1),?_⟩
    filter_upwards [k] with z hz
    exact basePoint.injective hz.2.1

theorem velocity {p : ℂ → Point} {v : ℂ → ℂ} (chart : Front p v 0 ∨ Back p v 0)
    (n : ordinate (p 0) ≠ 0) : deriv (abscissa ∘ p) 0 = v 0 := by
  rcases chart with ⟨u,w,a,b,k⟩|⟨u,w,a,b,o,k⟩
  · have m : abscissa ∘ p =ᶠ[𝓝 0] u := by
      filter_upwards [k] with z hz
      rw [Function.comp_apply,hz.2.1,basePoint_aff _ hz.1]
      rfl
    obtain ⟨l,h,g⟩ := k.self_of_nhds
    rw [h,basePoint_aff _ l] at n
    change w 0 ≠ 0 at n
    rw [m.deriv_eq,g,if_neg n]
  · obtain ⟨_,h,_⟩ := k.self_of_nhds
    rw [h,Quintic.inf,if_pos o,basePoint_none] at n
    exact (n rfl).elim

theorem scale (e : Y = Quintic.base) {p : Y.Curve → ℂ → Y.Curve} (x : Y.Curve)
    {v : ℂ → ℂ} {ρ : ℝ}
    (chart : Front (pointEquiv e ∘ p x) v 0 ∨ Back (pointEquiv e ∘ p x) v 0)
    (n : ordinate (pointEquiv e (p x 0)) ≠ 0)
    (a : Real.sqrt ρ * ‖v 0‖ = 2) :
    1 / ‖Forward.factor p x‖^2 = ρ := by
  have V := velocity chart n
  have k : abscissa ∘ pointEquiv e ∘ p x = fun z => Forward.abscissa (p x z) :=
    funext fun z => affine e (p x z)
  rw [k] at V
  have pos : 0 < Real.sqrt ρ := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (v 0))]
  have sq := Real.sq_sqrt (Real.sqrt_pos.mp pos).le
  have u : ‖v 0‖ ≠ 0 := by intro h; rw [h,mul_zero] at a; norm_num at a
  rw [Forward.factor,V,norm_div,Complex.norm_ofNat,div_pow]
  field_simp
  nlinarith [show ρ * ‖v 0‖^2 = 4 by rw [← sq,← mul_pow,a];norm_num]

#print axioms forward
#print axioms scale
end
end Bolza.Geo.SharedDisk
