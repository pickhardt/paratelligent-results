import CXCrossing

/-! # The Lorentz distance on the hyperboloid

For three points the Gram determinant is a square. Its nonnegativity
bounds the third side via the hyperbolic addition formula. If two
points have vanishing distance, the same determinant shows that their
pairings with every point agree. Three fixed probes recover the coordinates.
-/

namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 28000

theorem plane_gram (p q r : UnitVector) :
    (pair p r - pair p q * pair q r)^2 ≤
      (pair p q ^ 2 - 1) * (pair q r ^ 2 - 1) := by
  have h : 0 ≤
      pair p p * pair q q * pair r r + 2 * pair p q * pair q r * pair p r -
      pair p p * pair q r ^ 2 - pair q q * pair p r ^ 2 - pair r r * pair p q ^ 2 := by
    unfold pair
    convert sq_nonneg (p.time * (q.x*r.y - q.y*r.x) -
      p.x * (q.time*r.y - q.y*r.time) + p.y * (q.time*r.x - q.x*r.time)) using 1
    ring
  rw [UnitVector.self,UnitVector.self,UnitVector.self] at h
  linarith only [h]

private def probe : UnitVector := ⟨5/3,4/3,0,by norm_num,by norm_num⟩

theorem plane_time (p : UnitVector) : p.time = pair p base := by simp [pair,base]

private theorem probe_x (p : UnitVector) :
    p.x = 5/4 * p.time - 3/4 * pair p probe := by
  unfold pair probe
  dsimp
  ring

private theorem probe_y (p : UnitVector) :
    p.y = 5/4 * p.time - 3/4 * pair p probe.swap := by
  simp only [pair,probe,swap]
  ring

theorem vector_ext {p q : UnitVector} (ht : p.time = q.time)
    (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  congr

theorem eq_of_pair_one {p q : UnitVector} (h : pair p q = 1) : p = q := by
  have he (r : UnitVector) : pair p r = pair q r := by
    have k := plane_gram p q r
    rw [h,one_pow,sub_self,zero_mul,one_mul] at k
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _)))
  have ht : p.time = q.time := by rw [plane_time,plane_time q,he]
  exact vector_ext ht (by rw [probe_x,probe_x q,ht,he]) (by rw [probe_y,probe_y q,ht,he])

theorem inv_pair_nonneg (p q : UnitVector) : 0 ≤ invCosh (pair p q) :=
  log_nonneg (le_add_of_le_of_nonneg (p.large q) (sqrt_nonneg _))

private theorem plane_triangle (p q r : UnitVector) :
    invCosh (pair p r) ≤ invCosh (pair p q) + invCosh (pair q r) := by
  have u := inv_pair_nonneg p q
  have v := inv_pair_nonneg q r
  rw [← abs_of_nonneg (inv_pair_nonneg p r),← abs_of_nonneg (add_nonneg u v),← cosh_le_cosh,
    cosh_add,cosh_inverse (p.large r),cosh_inverse (p.large q),cosh_inverse (q.large r)]
  have bound := mul_nonneg (sinh_nonneg_iff.mpr u) (sinh_nonneg_iff.mpr v)
  apply sub_le_iff_le_add'.mp
  apply le_of_sq_le_sq _ bound
  rw [mul_pow,sinh_sq,sinh_sq,cosh_inverse (p.large q),cosh_inverse (q.large r)]
  exact plane_gram p q r

instance planeMetric : MetricSpace UnitVector where
  dist p q := invCosh (pair p q)
  dist_self p := by rw [UnitVector.self]; norm_num [invCosh]
  dist_comm p q := by rw [show pair p q = pair q p by unfold pair; ring]
  dist_triangle := plane_triangle
  eq_of_dist_eq_zero {p q} h := by
    change invCosh (pair p q) = 0 at h
    apply eq_of_pair_one
    rw [← cosh_inverse (p.large q),h,cosh_zero]

theorem plane_dist (p q : UnitVector) : dist p q = invCosh (p.pair q) := rfl

theorem cosh_dist (p q : UnitVector) : cosh (dist p q) = p.pair q :=
  cosh_inverse (p.large q)

theorem continuous_plane_pair (r : UnitVector) : Continuous (fun p => pair p r) := by
  simp_rw [← cosh_dist]
  exact Real.continuous_cosh.comp (continuous_id.dist continuous_const)

theorem continuous_time : Continuous UnitVector.time := by
  simpa only [← plane_time] using continuous_plane_pair base

theorem continuous_x : Continuous UnitVector.x := by
  rw [show UnitVector.x = _ from funext probe_x]
  exact (continuous_const.mul continuous_time).sub (continuous_const.mul (continuous_plane_pair probe))

theorem continuous_y : Continuous UnitVector.y := by
  rw [show UnitVector.y = _ from funext probe_y]
  exact (continuous_const.mul continuous_time).sub (continuous_const.mul (continuous_plane_pair probe.swap))

#print axioms planeMetric
#print axioms continuous_x
end
end Klein.Hexagonal
