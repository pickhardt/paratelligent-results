import NineteenAtlas

/-! # The inverse of the circular triangle chart

In the chart the two linear coordinates A = (1-P²)x and B = 2Py
are proportional to (1+t²,2t) for t in [0,Q]. The smaller root of
the corresponding quadratic is B/(A+√(A²-B²)). This expression
continues to work on the horizontal edge. The origin, where the
radial chart collapses a whole edge, is omitted from the triangle. -/

namespace Bolza.Triangle
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2300000

def arcParam (z : Plane) : ℝ :=
  let A := (1-P^2)*z.1
  let B := 2*P*z.2
  B / (A + Real.sqrt (A^2-B^2))

def unparam (z : Plane) : Plane :=
  let t := arcParam z
  (z.1 * (1+P^2*t^2)/(P*(1+t^2)),t/Q)

theorem unparam_meas : Measurable unparam := by
  unfold unparam arcParam
  fun_prop

private theorem arcParam_eq {C t : ℝ} (h : 0 < C) (ht : t ∈ Icc (0:ℝ) 1) :
    2*C*t / (C*(1+t^2)+Real.sqrt ((C*(1+t^2))^2-(2*C*t)^2)) = t := by
  have n : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  rw [show (C*(1+t^2))^2-(2*C*t)^2 = (C*(1-t^2))^2 by ring,
    Real.sqrt_sq (mul_nonneg h.le n),show C*(1+t^2)+C*(1-t^2) = 2*C by ring]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem arcParam_chart {r v : ℝ} (h : (r,v) ∈ rect) :
    arcParam (chart P Q (r,v)) = Q*v := by
  let C := r*P*(1-P^2)*(1+P^2*(Q*v)^2)⁻¹
  have rp : 0 < r := h.1.1
  have pp := valid.p0
  have ep : 0 < 1-P^2 := by nlinarith [valid.p1]
  have cp : 0 < C := by unfold C; positivity
  have vt : v ∈ Icc (0:ℝ) 1 := h.2
  have qt : Q*v ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg valid.q0.le vt.1,(mul_le_of_le_one_right valid.q0.le vt.2).trans valid.q1.le⟩
  have x : (1-P^2)*(chart P Q (r,v)).1 = C*(1+(Q*v)^2) := by
    simp only [C,chart]
    ring
  have y : 2*P*(chart P Q (r,v)).2 = 2*C*(Q*v) := by
    simp only [C,chart]
    ring
  simp only [arcParam,x,y]
  exact arcParam_eq cp qt

theorem unparam_chart {z : Plane} (hz : z ∈ rect) :
    unparam (chart P Q z) = z := by
  obtain ⟨r,v⟩ := z
  have hp := valid.p0
  have hq := valid.q0
  simp only [unparam,arcParam_chart hz]
  simp only [chart,Prod.mk.injEq]
  constructor <;> field_simp

theorem chart_unparam {z : Plane} (hz : z ∈ T) :
    chart P Q (unparam z) = z ∧ unparam z ∈ rect := by
  rw [← image] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  rw [unparam_chart hx]
  exact ⟨rfl,hx⟩

#print axioms unparam_chart
#print axioms chart_unparam
end
end Bolza.Triangle

namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens
noncomputable section
set_option maxHeartbeats 2900000
attribute [local instance] Model.meas Model.finite

theorem raw_base {m : Model} (g : TriangleCover m Triangle.P Triangle.Q) {d : ℕ}
    (p : Fin d → Lp ℝ 2 m.μ) (u : Fin d → m.X → ℝ)
    (hu : ∀ i, (p i : m.X → ℝ) =ᵐ[m.μ] u i)
    (code : ℝ → ℝ → Fin d → ℝ)
    (eq : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      ∀ j, u j (g.chart 0 z) = code (Triangle.unparam z).1 (Triangle.unparam z).2 j) :
    Base g.tiles p code := by
  have hx : ∀ᵐ x ∂line, x ∈ Set.Ioc (0:ℝ) 1 := by
    unfold line
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  have reps : ∀ᵐ z ∂m.μ, ∀ i, p i z = u i z := ae_all_iff.mpr hu
  filter_upwards [hx,g.ae 0 reps,g.valid.lift_ae eq] with x hx' rep e
  filter_upwards [ae_restrict_mem measurableSet_Icc,rep,e] with y hy h1 h2
  rw [Triangle.unparam_chart (show (x,y) ∈ Triangle.rect from ⟨hx',hy⟩)] at h2
  exact fun i => (h1 i).trans (h2 i)

#print axioms raw_base
end
end Bolza.Quasi.Mirrors
