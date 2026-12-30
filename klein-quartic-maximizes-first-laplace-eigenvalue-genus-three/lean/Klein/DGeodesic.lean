import DReflect

/-! # Exact subdivision in the hyperbolic plane

A nonnegative homogeneous combination of two points, renormalized
to the hyperboloid, lies metrically between them. The formula works
also for a degenerate segment and for crossings at an endpoint.
-/
namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

def PlaneLinear (f : UnitVector → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ p : UnitVector, f p = a*p.time + b*p.x + c*p.y

theorem linear_pair (o : UnitVector) : PlaneLinear (pair o) := by
  refine ⟨o.time,-o.x,-o.y,fun p => ?_⟩
  unfold pair
  ring

theorem linear_support (a b c : ℝ) (i : Fin 6) : PlaneLinear (support a b c i) := by
  let n := normal a b c i
  refine ⟨-n.t,n.x,n.y,fun p => ?_⟩
  rw [← normal_eval]
  change n.x * p.x + n.y * p.y - n.t * p.time = _
  ring

def PlaneMix (p q r : UnitVector) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ f, PlaneLinear f → f r = a*f p + b*f q

theorem normalize_two (p q : UnitVector) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u + v) :
    ∃ r : UnitVector, ∃ m : ℝ, 0 < m ∧
      ∀ f, PlaneLinear f → f r = u/m * f p + v/m * f q := by
  let t := u*p.time + v*q.time
  let x := u*p.x + v*q.x
  let y := u*p.y + v*q.y
  have tp : 0 < t := by
    apply lt_of_lt_of_le h
    have hp : 1 ≤ p.time := by rw [plane_time]; exact p.large _
    have hq : 1 ≤ q.time := by rw [plane_time]; exact q.large _
    exact add_le_add (le_mul_of_one_le_right hu hp) (le_mul_of_one_le_right hv hq)
  have n : 0 < t^2 - x^2 - y^2 := by
    have e : t^2 - x^2 - y^2 = (u+v)^2 + 2 * (u*v) * (pair p q - 1) := by
      unfold t x y pair
      linear_combination u^2 * p.norm + v^2 * q.norm
    rw [e]
    exact add_pos_of_pos_of_nonneg (pow_pos h _)
      (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hu hv)) (sub_nonneg.mpr (p.large q)))
  let m := √(t^2 - x^2 - y^2)
  have hm : 0 < m := sqrt_pos.mpr n
  let r : UnitVector := ⟨t/m,x/m,y/m,div_pos tp hm,by
    rw [div_pow,div_pow,div_pow,← sub_div,← sub_div,show m^2 = _ from sq_sqrt n.le,
      div_self n.ne']⟩
  refine ⟨r,m,hm,?_⟩
  rintro f ⟨a,b,c,e⟩
  rw [e,e,e]
  dsimp only [r,t,x,y]
  ring

namespace PlaneMix
variable {p q r : UnitVector}

theorem left (p q : UnitVector) : PlaneMix p q p :=
  ⟨1,0,zero_le_one,le_rfl,fun _ _ => by ring⟩

theorem right (p q : UnitVector) : PlaneMix p q q :=
  ⟨0,1,le_rfl,zero_le_one,fun _ _ => by ring⟩

theorem nonneg (h : PlaneMix p q r) {f} (hf : PlaneLinear f)
    (hp : 0 ≤ f p) (hq : 0 ≤ f q) : 0 ≤ f r := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  rw [e _ hf]
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private theorem coefficients {a b : ℝ}
    (e : ∀ f, PlaneLinear f → f r = a*f p + b*f q) :
    pair p r = a + b*pair p q ∧ pair q r = b + a*pair p q ∧
      a^2 + b^2 + 2*a*b*pair p q = 1 := by
  have comm (x y : UnitVector) : pair x y = pair y x := by unfold pair; ring
  have h := e _ (linear_pair p)
  have k := e _ (linear_pair q)
  rw [UnitVector.self,mul_one] at h
  rw [UnitVector.self,mul_one,comm q p,add_comm] at k
  have t := e _ (linear_pair r)
  rw [UnitVector.self,comm r p,comm r q,h,k] at t
  exact ⟨h,k,by linarith only [t]⟩

/-- A homogeneous combination lies in every open ball containing both endpoints. -/
theorem ball (h : PlaneMix p q r) (o : UnitVector) {R : ℝ}
    (hp : dist p o < R) (hq : dist q o < R) : dist r o < R := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨_,_,u⟩ := coefficients e
  have bound : a+b ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    linarith only [u,mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (p.large q))]
  have hr := lt_of_le_of_lt dist_nonneg hp
  have str {s : ℝ} (hs : 0 ≤ s) : cosh s < cosh R ↔ s < R := by
    rw [cosh_lt_cosh,abs_of_nonneg hs,abs_of_pos hr]
  rw [dist_comm] at hp hq ⊢
  rw [← str dist_nonneg,cosh_dist] at hp hq ⊢
  rw [e _ (linear_pair o)]
  have k : 0 ≤ max (pair o p) (pair o q) :=
    zero_le_one.trans ((o.large p).trans (le_max_left _ _))
  calc
    _ ≤ a*max (pair o p) (pair o q) + b*max (pair o p) (pair o q) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ ≤ max (pair o p) (pair o q) := by
      rw [← add_mul]
      exact mul_le_of_le_one_left k bound
    _ < _ := max_lt hp hq

/-- Two subsegments pay exactly the cost of the original segment. -/
theorem split (h : PlaneMix p q r) : dist p r + dist r q = dist p q := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨s,t,u⟩ := coefficients e
  have sin (x y : UnitVector) (v w : ℝ) (hw : 0 ≤ w)
      (k : pair x y = v + w*pair p q) (hn : v^2 + w^2 + 2*v*w*pair p q = 1) :
      sinh (dist x y) = w*sinh (dist p q) := by
    apply (sq_eq_sq₀ (sinh_nonneg_iff.mpr dist_nonneg)
      (mul_nonneg hw (sinh_nonneg_iff.mpr dist_nonneg))).mp
    rw [mul_pow,sinh_sq,sinh_sq,cosh_dist,cosh_dist,k]
    linear_combination hn
  rw [dist_comm r q,← inverse_cosh (add_nonneg dist_nonneg dist_nonneg),
    cosh_add,cosh_dist,cosh_dist,s,t,sin p r _ _ hb s u,
    sin q r _ _ ha t (by linarith only [u])]
  have eq : (a + b*pair p q) * (b + a*pair p q) +
      b*sinh (dist p q) * (a*sinh (dist p q)) = pair p q := by
    have k := sinh_sq (dist p q)
    rw [cosh_dist] at k
    linear_combination pair p q * u + a*b * k
  rw [eq,← cosh_dist,inverse_cosh dist_nonneg]

end PlaneMix

theorem split_mix (p q : UnitVector) (f : UnitVector → ℝ) (hf : PlaneLinear f)
    (hp : 0 ≤ f p) (hq : f q ≤ 0) : ∃ r : UnitVector, f r = 0 ∧ PlaneMix p q r := by
  rcases hp.eq_or_lt with z|z
  · exact ⟨p,z.symm,.left p q⟩
  obtain ⟨r,m,hm,e⟩ := normalize_two p q (neg_nonneg.mpr hq) hp
    (add_pos_of_nonneg_of_pos (neg_nonneg.mpr hq) z)
  refine ⟨r,?_,_,_,div_nonneg (neg_nonneg.mpr hq) hm.le,div_nonneg hp hm.le,e⟩
  rw [e _ hf]
  ring

theorem split_plane (p q : UnitVector) (f : UnitVector → ℝ) (hf : PlaneLinear f)
    (hp : 0 ≤ f p) (hq : f q ≤ 0) :
    ∃ r : UnitVector, f r = 0 ∧ dist p r + dist r q = dist p q := by
  obtain ⟨r,k,h⟩ := split_mix p q f hf hp hq
  exact ⟨r,k,h.split⟩

theorem split_support (a b c : ℝ) (i : Fin 6) (p q : UnitVector)
    (hp : 0 ≤ support a b c i p) (hq : support a b c i q ≤ 0) :
    ∃ r : UnitVector, support a b c i r = 0 ∧ dist p r + dist r q = dist p q :=
  split_plane p q _ (linear_support a b c i) hp hq

#print axioms split_support
#print axioms PlaneMix.ball
end
end Klein.Hexagonal
