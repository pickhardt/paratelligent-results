import PPatch

/-! Transport a primitive at the pole to the affine x-coordinate. -/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology InfinityChart
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

def lift (q : ℂ × ℂ → ℂ) (F : ℂ → ℂ) (r : Point) :=
  F (q (back (abscissa r) (ordinate r)))

theorem local_coords (r : Point) (hr : P (abscissa r) ≠ 0) (z : ℂ) :
    abscissa (LocalX.chart r z) = z ∧ ordinate (LocalX.chart r z) = LocalX.root r z := by
  rw [LocalX.chart,Quintic.basePoint_aff _ (LocalX.equation r hr z)]
  exact ⟨rfl,rfl⟩

theorem back_analytic {x y : ℂ → ℂ} {t : ℂ} (a : AnalyticAt ℂ x t)
    (b : AnalyticAt ℂ y t) (n : x t ≠ 0) :
    AnalyticAt ℂ (fun s => back (x s) (y s)) t :=
  (a.inv n).prod (b.fun_div (a.pow 3) (pow_ne_zero _ n))

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {F : ℂ → ℂ} {f : Diff}
  {A : ℝ} (ha : 0 < A)
  (good : ∀ x y : ℂ, A < ‖x‖ → y^2 = P x → Patch p q F f (back x y))
include ha good

theorem lift_analytic {g : ℂ → Point} {t : ℂ}
    (a : AnalyticAt ℂ (abscissa ∘ g) t) (b : AnalyticAt ℂ (ordinate ∘ g) t)
    (big : A < ‖abscissa (g t)‖) : AnalyticAt ℂ (lift q F ∘ g) t := by
  have h := good _ _ big (curve_eq (g t))
  have i := back_analytic a b (norm_pos_iff.mp (ha.trans big))
  let w := fun s => back (abscissa (g s)) (ordinate (g s))
  have a₁ : AnalyticAt ℂ (q ∘ w) t := h.parameter.comp (f:=w) (x:=t) i
  exact h.primitive.comp (f:=q ∘ w) (x:=t) a₁

theorem lift_deriv (r : Point) (hr : P (abscissa r) ≠ 0)
    (big : A < ‖abscissa r‖) :
    HasDerivAt (lift q F ∘ LocalX.chart r) (f (abscissa r) (ordinate r)) (abscissa r) := by
  let x := abscissa r
  let y := ordinate r
  let v := fun z => back z (LocalX.root r z)
  let t := q ∘ v
  have nx : x ≠ 0 := norm_pos_iff.mp (ha.trans big)
  have vx : v x = back x y := by simp only [v,x,LocalX.root_center _ hr,y]
  have a : AnalyticAt ℂ v x := back_analytic (x:=id) analyticAt_id (LocalX.analytic r hr) nx
  have h : Patch p q F f (v x) := by rw [vx]; exact good _ _ big (curve_eq r)
  have atx : AnalyticAt ℂ t x := h.parameter.comp a
  have left : affineX p ∘ t =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds big)] with z hz
    have l := good z _ hz (LocalX.equation r hr z)
    change 1 / (p (q (back z (LocalX.root r z)))).1 = z
    rw [l.inverse]
    simp [back]
  have ex : p (t x) = back x y := h.inverse.trans vx
  have ay : affineY p (t x) = y := by
    rw [affineY,ex]
    simp only [back]
    field_simp
  have ax : affineX p (t x) = x := left.self_of_nhds
  have u : AnalyticAt ℂ p (t x) := h.point
  have da : AnalyticAt ℂ (affineX p) (t x) :=
    analyticAt_const.fun_div (analyticAt_fst.comp u) (by
      change (p (t x)).1 ≠ 0
      rw [ex]
      exact inv_ne_zero nx)
  have chain : deriv (affineX p) (t x) * deriv t x = 1 := by
    have d := da.differentiableAt.hasDerivAt.comp x atx.differentiableAt.hasDerivAt
    exact d.deriv.symm.trans (left.deriv_eq.trans (deriv_id x))
  have hd : HasDerivAt F (differential p f (t x)) (t x) := h.derivative
  have ef : differential p f (t x) * deriv t x = f x y := by
    rw [differential,ax,ay,mul_right_comm,chain,one_mul]
  have d := hd.comp x atx.differentiableAt.hasDerivAt
  rw [ef] at d
  refine d.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro z
  simp only [Function.comp_apply,lift,(local_coords r hr z).1,(local_coords r hr z).2]
  rfl

#print axioms lift_analytic
#print axioms lift_deriv
end
end Bolza.Geo.Pole
