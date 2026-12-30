import Mirror

/-! Quantitative projection of the reflected column. All norms in this
module are nonnegative reals. The analytic input includes the tile bounds,
Green identities, Bochner estimates and trace inequality. -/
namespace Klein
set_option maxHeartbeats 2000000

private theorem norm_le {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hh
  linarith only [h,mul_pos (sub_pos.mpr hh) (show 0 < a + b by linarith)]

/-- Volume norms through order two and the two boundary traces. -/
structure TileNorms where
  u : ℝ
  v : ℝ
  w : ℝ
  p : ℝ
  q : ℝ
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  w0 : 0 ≤ w
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  traceValue : p^2 ≤ 400*(u^2 + u*v)
  traceGrad : q^2 ≤ 400*(v^2 + v*w)

theorem TileNorms.traces (z : TileNorms) {a : ℝ} (ha : 0 ≤ a)
    (u : z.u ≤ 3.3*a) (v : z.v ≤ 3.3*a) (w : z.w ≤ 3.3*a) :
    z.p + z.q ≤ 200*a := by
  have ap : 0 ≤ 3.3*a := by linarith
  have p : z.p ≤ 100*a := by
    apply norm_le (by linarith)
    linarith only [z.traceValue,pow_le_pow_left₀ z.u0 u 2,
      mul_le_mul u v z.v0 ap,sq_nonneg a]
  have q : z.q ≤ 100*a := by
    apply norm_le (by linarith)
    linarith only [z.traceGrad,pow_le_pow_left₀ z.v0 v 2,
      mul_le_mul v w z.w0 ap,sq_nonneg a]
  linarith

/-- Y is the projected column, E the projection error and W the solution
on the orthogonal complement. R and J dominate the volume residual and the
two jump norms. The Poincaré and Bochner inequalities apply to smooth
global columns, whereas the energy estimate for E includes both jumps. -/
structure LocalColumn (g : ℝ) where
  l : ℝ
  decimal : 2.67793290664786 < l ∧ l < 2.67793290664787
  spectrum : 2.575 < g ∧ g < 2.71
  area : ℝ
  areaRange : 24 ≤ area ∧ area ≤ 32
  F : ℝ
  Y : TileNorms
  W : TileNorms
  E : TileNorms
  R : ℝ
  J : ℝ
  r0 : 0 ≤ R
  j0 : 0 ≤ J
  residual : R^2 ≤ area*(1/10^40)^2
  jump : J^2 ≤ 504*(1/10^29)^2
  density : 54.5*area ≤ F^2 ∧ F^2 ≤ 57.5*area
  pythagoras : F^2 = Y.u^2 + E.u^2
  firstEnergy : Y.v^2 = g*Y.u^2
  firstBochner : Y.w^2 = g^2*Y.u^2 + Y.v^2
  poincare : 5.5*W.u^2 ≤ W.v^2
  inverseEnergy : W.v^2 ≤ l*W.u^2 + E.u*W.u
  inverseBochner : W.w^2 ≤ (E.u + l*W.u)^2 + W.v^2
  greenError : E.u^2 ≤ R*W.u + J*(W.p + W.q)
  greenFirst : |g-l| *Y.u^2 ≤ R*Y.u + J*(Y.p + Y.q)
  triangleGrad : E.v ≤ 600 + Y.v
  triangleHess : E.w ≤ 6000 + Y.w
  broken : E.v^2 ≤ l*E.u^2 + R*E.u + J*(E.p + E.q)

namespace LocalColumn
variable {g : ℝ} (a : LocalColumn g)

theorem residualBounds : a.R ≤ 1/10^39 ∧ a.J ≤ 3/10^28 := by
  constructor
  · apply norm_le (by norm_num)
    linarith only [a.residual,a.areaRange.2]
  · apply norm_le (by norm_num)
    linarith only [a.jump]

theorem inverseBounds : a.W.u ≤ 0.4*a.E.u ∧ a.W.p + a.W.q ≤ 200*a.E.u := by
  have h : a.l ≤ 2.69 := by linarith only [a.decimal.2]
  have u : a.W.u ≤ 0.4*a.E.u := by
    by_contra! hh
    have hp : 0 < a.W.u := by linarith only [hh,a.E.u0]
    linarith only [a.poincare,a.inverseEnergy,mul_le_mul_of_nonneg_right h (sq_nonneg a.W.u),
      mul_lt_mul_of_pos_right hh hp,sq_nonneg a.W.u]
  have v2 : a.W.v^2 ≤ a.E.u^2 := by
    linarith only [a.inverseEnergy,mul_le_mul_of_nonneg_right h (sq_nonneg a.W.u),
      pow_le_pow_left₀ a.W.u0 u 2,mul_le_mul_of_nonneg_left u a.E.u0,sq_nonneg a.E.u]
  refine ⟨u, a.W.traces a.E.u0 (by linarith only [u,a.E.u0]) ?_ ?_⟩
  · linarith only [norm_le a.E.u0 v2,a.E.u0]
  · have d : a.E.u + a.l*a.W.u ≤ 2.1*a.E.u := by
      linarith only [mul_le_mul_of_nonneg_right h a.W.u0,u,a.E.u0]
    have d0 : 0 ≤ a.E.u + a.l*a.W.u := add_nonneg a.E.u0
      (mul_nonneg (by linarith only [a.decimal.1]) a.W.u0)
    apply norm_le (by linarith only [a.E.u0])
    linarith only [a.inverseBochner,pow_le_pow_left₀ d0 d 2,v2,sq_nonneg a.E.u]

theorem volumeError : a.E.u ≤ 1/10^24 := by
  obtain ⟨r,j⟩ := a.residualBounds
  obtain ⟨u,w⟩ := a.inverseBounds
  by_contra! hh
  linarith only [a.greenError,mul_le_mul r u a.W.u0 (by norm_num),
    mul_le_mul j w (add_nonneg a.W.p0 a.W.q0) (by norm_num),
    mul_lt_mul_of_pos_right hh (show 0 < a.E.u by linarith),a.E.u0]

theorem firstBounds : a.Y.v ≤ 2*a.Y.u ∧ a.Y.w ≤ 3.3*a.Y.u := by
  have v : a.Y.v^2 ≤ 2.71*a.Y.u^2 := by
    rw [a.firstEnergy]
    exact mul_le_mul_of_nonneg_right a.spectrum.2.le (sq_nonneg _)
  constructor
  · apply norm_le (by linarith only [a.Y.u0])
    linarith only [v,sq_nonneg a.Y.u]
  · apply norm_le (by linarith only [a.Y.u0])
    have e := pow_le_pow_left₀ (show 0 ≤ g by linarith only [a.spectrum.1]) a.spectrum.2.le 2
    linarith only [a.firstBochner,mul_le_mul_of_nonneg_right e (sq_nonneg a.Y.u),v,sq_nonneg a.Y.u]

def projection : Projection g where
  l := a.l
  normY := a.Y.u
  decimal := a.decimal
  size := by
    by_contra! h
    linarith only [a.density.1,a.areaRange.1,a.pythagoras,
      pow_le_pow_left₀ a.E.u0 a.volumeError 2,pow_le_pow_left₀ a.Y.u0 h.le 2]
  residual := by
    have w := a.Y.traces a.Y.u0 (by linarith only [a.Y.u0])
      (by linarith only [a.Y.u0,a.firstBounds.1]) a.firstBounds.2
    obtain ⟨r,j⟩ := a.residualBounds
    linarith only [a.greenFirst,mul_le_mul_of_nonneg_right r a.Y.u0,
      mul_le_mul j w (add_nonneg a.Y.p0 a.Y.q0) (by norm_num)]

theorem brokenTraces : a.E.p ≤ 1/10^9 ∧ a.E.q^2 ≤ 4800000*a.E.v := by
  have y : a.Y.u ≤ 300 := by
    apply norm_le (by norm_num)
    linarith only [a.pythagoras,sq_nonneg a.E.u,a.density.2,a.areaRange.2]
  have v : a.E.v ≤ 2000 := by linarith only [a.triangleGrad,a.firstBounds.1,y]
  have w : a.E.w ≤ 10000 := by linarith only [a.triangleHess,a.firstBounds.2,y]
  constructor
  · apply norm_le (by norm_num)
    linarith only [a.E.traceValue,pow_le_pow_left₀ a.E.u0 a.volumeError 2,
      mul_le_mul a.volumeError v a.E.v0 (by norm_num)]
  · linarith only [a.E.traceGrad,mul_le_mul_of_nonneg_right v a.E.v0,
      mul_le_mul_of_nonneg_left w a.E.v0]

theorem gradientError : a.E.v ≤ 1/10^15 := by
  obtain ⟨r,j⟩ := a.residualBounds
  obtain ⟨p,q⟩ := a.brokenTraces
  by_contra! h
  have sq := mul_le_mul_of_nonneg_right h.le a.E.v0
  have lin : a.E.q ≤ 10^11*a.E.v := by
    apply norm_le (by linarith only [a.E.v0])
    linarith only [q,sq,a.E.v0]
  have hL : a.l ≤ 2.69 := by linarith only [a.decimal.2]
  linarith only [a.broken,sq,h,mul_le_mul r a.volumeError a.E.u0 (by norm_num),
    mul_le_mul j (add_le_add p lin) (add_nonneg a.E.p0 a.E.q0) (by norm_num),
    mul_le_mul hL (pow_le_pow_left₀ a.E.u0 a.volumeError 2) (sq_nonneg _) (by norm_num)]

theorem boundaryGradient : a.E.q ≤ 1/10^4 := by
  apply norm_le (by norm_num)
  linarith only [a.brokenTraces.2,a.gradientError]
end LocalColumn
#print axioms LocalColumn.projection
#print axioms LocalColumn.gradientError
#print axioms LocalColumn.boundaryGradient
end Klein
