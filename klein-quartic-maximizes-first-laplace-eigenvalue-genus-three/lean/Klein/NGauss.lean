import NCone
import NRepeat

/-! # The divergence theorem on the (2,3,7) triangle
The triangle is the cone over its curved side, with vertex at the origin. The curved side
is the image of the long vertical side of the projective model. This proves the statement
`ChamberGauss`. -/
namespace Klein.Gauss
open MeasureTheory Set Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability Stability.Tiles Stability.Tiles.Atlas Klein.Column Sector
open Repeat (pairing pairL)
noncomputable section
set_option maxHeartbeats 1600000

/-! ### The curved side -/

def a (v : ℝ) : ℝ := c/(1+w (1,v))
def b (v : ℝ) : ℝ := h*v/(1+w (1,v))
def a' (v : ℝ) : ℝ := ab (1,v)
def b' (v : ℝ) : ℝ := bb (1,v)

theorem mem {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : ((1:ℝ),v) ∈ Triangle.T := ⟨hv.1,hv.2,le_rfl⟩
theorem Ψ_side (v : ℝ) : Ψ (1,v) = (a v,b v) := by simp [Ψ,a,b]

theorem curve : Cone.Curve a b a' b' := by
  have key (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : HasDerivAt (fun v => (a v,b v)) (a' v,b' v) v := by
    have := (hasDΨ (mem hv)).comp_hasDerivAt v ((hasDerivAt_const v (1:ℝ)).prodMk (hasDerivAt_id v))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => (Ψ_side v).symm)
    simp [dΨ,Matrix.toLin_finTwoProd_toContinuousLinearMap,a',b']
  have kc : ContinuousOn (fun v : ℝ => k (1,v)) (Icc 0 1) := k_cont.comp (by fun_prop : Continuous fun v : ℝ => ((1:ℝ),v)).continuousOn fun v hv => mem hv
  have ic : ContinuousOn (fun v : ℝ => 1/(1+w (1,v))) (Icc 0 1) := inv_cont.comp (by fun_prop : Continuous fun v : ℝ => ((1:ℝ),v)).continuousOn fun v hv => mem hv
  refine ⟨fun v hv => (key v hv).fst,fun v hv => (key v hv).snd,?_,?_⟩
  · unfold a' ab
    exact continuousOn_const.mul ((by fun_prop : Continuous fun v : ℝ => c*(1:ℝ)*(h*v)).continuousOn.mul kc)
  · unfold b' bb
    exact continuousOn_const.mul (ic.add ((by fun_prop : Continuous fun v : ℝ => (h*v)^2).continuousOn.mul kc))

theorem a_pos (v : ℝ) : 0 < a v := div_pos c_pos (by linarith [w_nonneg (1,v)])
theorem ratio (v : ℝ) : c*b v = h*v*a v := by unfold a b; ring

theorem jacobian {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 < a v*b' v-a' v*b v := by
  have : 0 < w (1,v) := by linarith [(w_bound (mem hv)).1]
  have e : a v*b' v-a' v*b v = c*h/(1+w (1,v))^2 := by unfold a b a' b' ab bb; field_simp; ring
  have := c_pos; have := h_pos
  rw [e]; positivity

theorem norm_side {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : a v^2+b v^2 < 1 ∧ 2*a v = c*(1+(a v^2+b v^2)) := by
  have n := norm_Ψ (mem hv)
  rw [Ψ_side] at n; simp only at n
  have p := (w_bound (mem hv)).1
  have q : 0 < 1+w (1,v) := by linarith
  rw [n]; constructor
  · rw [div_lt_one q]; linarith
  · unfold a; field_simp; ring

theorem image : Cone.P a b '' (Ioc 0 1 ×ˢ Icc 0 1) = S \ {0} := by
  have c0 := c_pos; have h0 := h_pos; have cp := cos_pos; have sp := sin_pos
  have hc : Real.cos t₀*h = c*Real.sin t₀ := by unfold h; field_simp
  ext y; constructor
  · rintro ⟨⟨r,v⟩,⟨hr,hv⟩,rfl⟩
    have ap := a_pos v
    obtain ⟨n,e⟩ := norm_side hv
    have bp : 0 ≤ b v := by have := ratio v; have : 0 ≤ c*b v := by rw [this]; exact mul_nonneg (mul_nonneg h0.le hv.1) ap.le
                            exact nonneg_of_mul_nonneg_right this c0
    have m := norm_pair (Cone.P a b (r,v))
    simp only [Cone.P] at m
    have m' : (r*a v)^2+(r*b v)^2 = r^2*(a v^2+b v^2) := by ring
    have N0 : 0 ≤ a v^2+b v^2 := by positivity
    have r2 : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · have : ‖(⟨r*a v,r*b v⟩ : ℂ)‖^2 < 1 := by rw [m,m']; nlinarith
      change ‖(⟨r*a v,r*b v⟩ : ℂ)‖ < 1
      nlinarith [norm_nonneg (⟨r*a v,r*b v⟩ : ℂ)]
    · exact mul_nonneg hr.1.le bp
    · change Real.cos t₀*(r*b v) ≤ Real.sin t₀*(r*a v)
      have : Real.cos t₀*b v ≤ Real.sin t₀*a v := by
        refine le_of_mul_le_mul_left ?_ c0
        calc c*(Real.cos t₀*b v) = Real.cos t₀*(c*b v) := by ring
          _ = (Real.cos t₀*h)*a v*v := by rw [ratio]; ring
          _ = c*(Real.sin t₀*a v)*v := by rw [hc]; ring
          _ ≤ c*(Real.sin t₀*a v) := mul_le_of_le_one_right (by positivity) hv.2
      nlinarith [hr.1]
    · change 2*(r*a v) ≤ c*(1+‖(⟨r*a v,r*b v⟩ : ℂ)‖^2)
      rw [m,m',show 2*(r*a v) = r*(2*a v) by ring,e]
      have : 0 ≤ (1-r)*(1-r*(a v^2+b v^2)) := mul_nonneg (by linarith [hr.2]) (by nlinarith [hr.1,hr.2])
      nlinarith
    · intro z
      have : r*a v = 0 := congrArg Prod.fst z
      exact (mul_pos hr.1 ap).ne' this
  · rintro ⟨⟨n1,y0,yx,xc⟩,ne⟩
    have m := norm_pair y
    change ‖(⟨y.1,y.2⟩ : ℂ)‖ < 1 at n1
    change 0 ≤ y.2 at y0
    change Real.cos t₀*y.2 ≤ Real.sin t₀*y.1 at yx
    change 2*y.1 ≤ c*(1+‖(⟨y.1,y.2⟩ : ℂ)‖^2) at xc
    rw [m] at xc
    have R1 : y.1^2+y.2^2 < 1 := by rw [←m]; nlinarith [norm_nonneg (⟨y.1,y.2⟩ : ℂ)]
    have xp : 0 < y.1 := by
      have x0 : 0 ≤ y.1 := by
        have := (mul_nonneg cp.le y0).trans yx
        exact nonneg_of_mul_nonneg_right this sp
      refine x0.lt_of_ne fun z => ne ?_
      have : y.2 = 0 := by rw [←z,mul_zero] at yx; nlinarith
      exact Prod.ext z.symm this
    let v := c*y.2/(h*y.1)
    have hv : v ∈ Icc (0:ℝ) 1 := by
      refine ⟨by positivity,?_⟩
      rw [div_le_one (by positivity)]
      refine le_of_mul_le_mul_left ?_ cp
      calc Real.cos t₀*(c*y.2) = c*(Real.cos t₀*y.2) := by ring
        _ ≤ c*(Real.sin t₀*y.1) := mul_le_mul_of_nonneg_left yx c0.le
        _ = Real.cos t₀*(h*y.1) := by rw [←mul_assoc,←hc]; ring
    have ap := a_pos v
    obtain ⟨n,e⟩ := norm_side hv
    let r := y.1/a v
    have rp : 0 < r := div_pos xp ap
    have e1 : r*a v = y.1 := div_mul_cancel₀ _ ap.ne'
    have e2 : r*b v = y.2 := by
      have : c*(r*b v) = c*y.2 := by
        rw [show c*(r*b v) = r*(c*b v) by ring,ratio,show r*(h*v*a v) = h*v*(r*a v) by ring,e1]
        simp only [v]; field_simp; ring
      exact mul_left_cancel₀ c0.ne' this
    refine ⟨(r,v),⟨⟨rp,?_⟩,hv⟩,Prod.ext e1 e2⟩
    by_contra g; push_neg at g
    rw [←e1,←e2,show (r*a v)^2+(r*b v)^2 = r^2*(a v^2+b v^2) by ring] at R1
    rw [←e1,←e2,show (r*a v)^2+(r*b v)^2 = r^2*(a v^2+b v^2) by ring,show 2*(r*a v) = r*(2*a v) by ring,e] at xc
    have N0 : 0 < a v^2+b v^2 := by positivity
    have x1 : r*(1+(a v^2+b v^2)) ≤ 1+r^2*(a v^2+b v^2) := by
      refine le_of_mul_le_mul_left ?_ c0; linarith
    have : r*(a v^2+b v^2) < 1 := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr g) (sub_pos.mpr this)]

theorem inj : InjOn (Cone.P a b) (Ioc 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨r,v⟩ ⟨hr,hv⟩ ⟨r',v'⟩ ⟨hr',hv'⟩ e
  have e1 : r*a v = r'*a v' := congrArg Prod.fst e
  have e2 : r*b v = r'*b v' := congrArg Prod.snd e
  have x : r*(h*v*a v) = r'*(h*v'*a v') := by rw [←ratio,←ratio]; linear_combination c*e2
  have p := mul_pos hr.1 (a_pos v)
  have vv : v = v' := by
    have : (h*(r*a v))*v = (h*(r*a v))*v' := by linear_combination x-h*v'*e1
    exact mul_left_cancel₀ (mul_pos h_pos p).ne' this
  subst vv
  exact Prod.ext (mul_right_cancel₀ (a_pos v).ne' e1) rfl

/-- The integral over the triangle, on the square. -/
theorem chamber (F : ℝ × ℝ → ℝ) : (∫ y in S, F y) = ∫ p in Cone.Q, p.1*F (Cone.P a b p)*(a p.2*b' p.2-a' p.2*b p.2) := by
  rw [←Cone.area curve (fun v hv => jacobian hv) inj,image]
  refine setIntegral_congr_set (diff_ae_eq_self.mpr ?_).symm
  exact measure_mono_null inter_subset_right (measure_singleton _)

theorem closed_maps : MapsTo (Cone.P a b) Cone.Q S := by
  rintro ⟨r,v⟩ ⟨hr,hv⟩
  rcases hr.1.eq_or_lt with z|z
  · have : Cone.P a b (r,v) = 0 := by simp only at z; simp [Cone.P,←z]
    rw [this,←Sector.image]
    exact ⟨0,⟨le_rfl,le_rfl,zero_le_one⟩,by simp [Ψ]⟩
  · exact (image ▸ mem_image_of_mem _ (show (r,v) ∈ Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from ⟨⟨z,hr.2⟩,hv⟩) : Cone.P a b (r,v) ∈ S \ {0}).1

/-! ### The three walls -/

theorem c_height : c*ht = 1 := by
  have : ht ≠ 0 := by linarith only [height.1]
  rw [c,Hurwitz.radial_eq]; field_simp
theorem R_sq : geoRad^2 = ht^2-1 := Real.sq_sqrt (by nlinarith only [height.1])
theorem R_pos : 0 < geoRad := by linarith only [geoRadius.1]

def θ (y : ℝ) : ℝ := angle*((1+y)/2)
def x₂ (y : ℝ) : ℝ := ht-geoRad*Real.cos (θ y)
def y₂ (y : ℝ) : ℝ := geoRad*Real.sin (θ y)

theorem spiral_eq (y : ℝ) : Slice.spiral (-(Complex.I*angle)) y = ⟨Real.cos (θ y),-Real.sin (θ y)⟩ := by
  have : -(Complex.I*angle)*Slice.center y = ((-θ y:ℝ):ℂ)*Complex.I := by
    simp only [Slice.center,θ]; push_cast; ring
  rw [Slice.spiral,this]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  · rw [Complex.exp_ofReal_mul_I_im,Real.sin_neg]

theorem pt_two (y : ℝ) : pt 2 y = pairing (x₂ y,y₂ y) := by
  change (ht:ℂ)-geoRad*Slice.spiral (-(Complex.I*angle)) y = _
  rw [spiral_eq]; apply Complex.ext <;> simp [pairing,x₂,y₂]

theorem out_two (y : ℝ) : Radial.outward 2 y = ⟨Real.cos (θ y),-Real.sin (θ y)⟩ := by
  rw [←spiral_eq]
  change -(Complex.I*Complex.I*Slice.spiral (-(Complex.I*angle)) y) = _
  rw [Complex.I_mul_I,neg_one_mul,neg_neg]

theorem circle (y : ℝ) : 2*x₂ y = c*(1+(x₂ y^2+y₂ y^2)) := by
  have e : 1+(x₂ y^2+y₂ y^2) = 2*ht*x₂ y := by
    unfold x₂ y₂; linear_combination geoRad^2*Real.sin_sq_add_cos_sq (θ y)+R_sq
  rw [e]; linear_combination (-2*x₂ y)*c_height

/-- The height on the long side of the projective triangle. -/
def ν (y : ℝ) : ℝ := c*y₂ y/(h*x₂ y)

theorem x_pos (y : ℝ) : 0 < x₂ y := by
  have := circle y; have := c_pos
  have : 0 < c*(1+(x₂ y^2+y₂ y^2)) := by positivity
  linarith

theorem follow {y : ℝ} (n : x₂ y^2+y₂ y^2 < 1) : a (ν y) = x₂ y ∧ b (ν y) = y₂ y := by
  have xp := x_pos y; have e := circle y; have c0 := c_pos; have h0 := h_pos
  set N := x₂ y^2+y₂ y^2 with hN
  have N0 : 0 ≤ N := by positivity
  have Np : 0 < 1+N := by linarith
  have cx : c = 2*x₂ y/(1+N) := by rw [e]; field_simp
  have hν : h*ν y = 2*y₂ y/(1+N) := by
    have : h*ν y = c*y₂ y/x₂ y := by unfold ν; field_simp; ring
    rw [this,cx]; field_simp; ring
  have wq : w (1,ν y) = (1-N)/(1+N) := by
    have : 1-q (1,ν y) = ((1-N)/(1+N))^2 := by
      rw [q]; simp only [mul_one]
      rw [hν,cx,div_pow,div_pow,div_pow,←add_div,show (2*x₂ y)^2+(2*y₂ y)^2 = 4*N by rw [hN]; ring]; field_simp; ring
    rw [w,this,Real.sqrt_sq (div_nonneg (by linarith) Np.le)]
  have s : 1+w (1,ν y) = 2/(1+N) := by rw [wq]; field_simp; ring
  constructor
  · unfold a; rw [s,cx]; field_simp
  · unfold b; rw [s,hν]; field_simp

theorem small {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) : x₂ y^2+y₂ y^2 < 1 := by
  have r := Atlas.radius 2 y (abs_le.mpr hy)
  have n := norm_pair (x₂ y,y₂ y)
  rw [pt_two] at r
  change ‖pairing (x₂ y,y₂ y)‖^2 = _ at n
  rw [←n]; nlinarith [norm_nonneg (pairing (x₂ y,y₂ y))]

theorem x_deriv (y : ℝ) : HasDerivAt x₂ (geoRad*angle/2*Real.sin (θ y)) y := by
  have t : HasDerivAt θ (angle*(1/2)) y := (((hasDerivAt_id y).const_add 1).div_const 2).const_mul angle
  exact ((t.cos.const_mul geoRad).const_sub ht).congr_deriv (by ring)
theorem y_deriv (y : ℝ) : HasDerivAt y₂ (geoRad*angle/2*Real.cos (θ y)) y := by
  have t : HasDerivAt θ (angle*(1/2)) y := (((hasDerivAt_id y).const_add 1).div_const 2).const_mul angle
  exact (t.sin.const_mul geoRad).congr_deriv (by ring)
theorem x_cont : Continuous x₂ := continuous_iff_continuousAt.mpr fun y => (x_deriv y).continuousAt
theorem y_cont : Continuous y₂ := continuous_iff_continuousAt.mpr fun y => (y_deriv y).continuousAt

def ν' (y : ℝ) : ℝ := (c*(geoRad*angle/2*Real.cos (θ y))*(h*x₂ y)-c*y₂ y*(h*(geoRad*angle/2*Real.sin (θ y))))/(h*x₂ y)^2
theorem ν_deriv (y : ℝ) : HasDerivAt ν (ν' y) y :=
  ((y_deriv y).const_mul c).div ((x_deriv y).const_mul h) (mul_pos h_pos (x_pos y)).ne'
theorem ν'_cont : Continuous ν' := by
  have := x_cont; have := y_cont
  have t : Continuous θ := by unfold θ; fun_prop
  unfold ν'
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero 2 (mul_pos h_pos (x_pos y)).ne'

theorem ν_range {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) : 0 ≤ ν y := by
  have t : 0 ≤ θ y := mul_nonneg angleRange.1 (by linarith [hy.1])
  have t' : θ y ≤ Real.pi := by
    have : θ y ≤ angle := mul_le_of_le_one_right angleRange.1 (by linarith [hy.2])
    linarith [angleRange.2,Real.pi_pos]
  exact div_nonneg (mul_nonneg c_pos.le (mul_nonneg R_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi t t'))) (mul_pos h_pos (x_pos y)).le

theorem corner : x₂ 1 = edgeQ*Real.cos t₀ ∧ y₂ 1 = edgeQ*Real.sin t₀ := by
  have t : θ 1 = angle := by unfold θ; norm_num
  have R0 := R_pos
  have s : geoRad*Real.sin angle = edgeQ*Real.sin t₀ := by
    rw [angle,Real.sin_arcsin (by linarith only [argRange.1]) argRange.2,arg]; field_simp
  refine ⟨?_,by rw [y₂,t,s]⟩
  have q2 : edgeQ^2-2*(ht*Real.cos t₀)*edgeQ+1 = 0 := by
    have : 0 ≤ (ht*Real.cos t₀)^2-1 := by
      have := hcos.1; norm_num at this; nlinarith
    have := Real.sq_sqrt this
    unfold edgeQ; linear_combination this
  have sq : (geoRad*Real.cos angle)^2 = (ht-edgeQ*Real.cos t₀)^2 := by
    linear_combination geoRad^2*Real.sin_sq_add_cos_sq angle+R_sq-(geoRad*Real.sin angle+edgeQ*Real.sin t₀)*s-edgeQ^2*Real.sin_sq_add_cos_sq t₀-q2
  have p1 : 0 ≤ geoRad*Real.cos angle := mul_nonneg R0.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [angleRange.1,Real.pi_pos],angleRange.2⟩)
  have p2 : 0 ≤ ht-edgeQ*Real.cos t₀ := by
    have := Real.cos_le_one t₀; have := height.1; have := eqb.2; have := eqb.1
    norm_num at *; nlinarith
  rw [x₂,t,(pow_left_inj₀ p1 p2 two_ne_zero).mp sq]; ring

theorem start : x₂ (-1) = edgeP ∧ y₂ (-1) = 0 := by
  have t : θ (-1) = 0 := by unfold θ; norm_num
  simp [x₂,y₂,t,edgeP]

theorem ν_start : ν (-1) = 0 := by simp [ν,start.2]
theorem ν_end : ν 1 = 1 := by
  have := c_pos; have := cos_pos; have := sin_pos
  have q : edgeQ ≠ 0 := by have := eqb.1; norm_num at this; intro z; rw [z] at this; norm_num at this
  rw [ν,corner.1,corner.2,h]; field_simp; ring

theorem side_start : a 0 = edgeP ∧ b 0 = 0 := by
  have := follow (small (y:=-1) ⟨le_rfl,by norm_num⟩)
  rwa [ν_start,start.1,start.2] at this
theorem side_end : a 1 = edgeQ*Real.cos t₀ ∧ b 1 = edgeQ*Real.sin t₀ := by
  have := follow (small (y:=1) ⟨by norm_num,le_rfl⟩)
  rwa [ν_end,corner.1,corner.2] at this

theorem ν'_nonneg {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) : 0 ≤ ν' y := by
  have t0 : 0 ≤ θ y := mul_nonneg angleRange.1 (by linarith [hy.1])
  have t1 : θ y ≤ angle := mul_le_of_le_one_right angleRange.1 (by linarith [hy.2])
  have k : Real.cos angle ≤ Real.cos (θ y) := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith [angleRange.2,Real.pi_pos]) t1
  have m : 0 ≤ ht*Real.cos (θ y)-geoRad := by
    have := cosU.1; have := height.1; have := geoRadius.2
    norm_num at *; nlinarith
  have c0 := c_pos; have h0 := h_pos; have R0 := R_pos; have a0 := angleRange.1
  refine div_nonneg ?_ (sq_nonneg _)
  have : c*(geoRad*angle/2*Real.cos (θ y))*(h*x₂ y)-c*y₂ y*(h*(geoRad*angle/2*Real.sin (θ y))) = c*h*(geoRad*angle/2)*(ht*Real.cos (θ y)-geoRad) := by
    unfold x₂ y₂; linear_combination (-c*h*(geoRad*angle/2)*geoRad)*Real.sin_sq_add_cos_sq (θ y)
  rw [this]; positivity

theorem ν_le {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) : ν y ≤ 1 := by
  rw [←ν_end]
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (ν_deriv y).continuousAt.continuousWithinAt) (fun y _ => (ν_deriv y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hy ⟨by norm_num,le_rfl⟩ hy.2
  rw [(ν_deriv y).deriv]; exact ν'_nonneg (interior_subset hy)

/-- The two parametrizations of the curved side have the same velocity. -/
theorem velocity {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) :
    a' (ν y)*ν' y = geoRad*angle/2*Real.sin (θ y) ∧ b' (ν y)*ν' y = geoRad*angle/2*Real.cos (θ y) := by
  have m : ν y ∈ Icc (0:ℝ) 1 := ⟨ν_range hy,ν_le hy⟩
  have o : ∀ᶠ z in nhds y, x₂ z^2+y₂ z^2 < 1 := by
    have := x_cont; have := y_cont
    exact (by fun_prop : Continuous fun z => x₂ z^2+y₂ z^2).continuousAt.eventually_lt continuousAt_const (small hy)
  constructor
  · exact ((curve.da _ m).comp y (ν_deriv y)).unique ((x_deriv y).congr_of_eventuallyEq (o.mono fun z hz => (follow hz).1))
  · exact ((curve.db _ m).comp y (ν_deriv y)).unique ((y_deriv y).congr_of_eventuallyEq (o.mono fun z hz => (follow hz).2))

/-! ### The theorem -/

theorem wall_int (f : ℝ → ℝ) : (∫ y in Atlas.interval, f y) = ∫ y in (-1:ℝ)..1, f y := by
  rw [Atlas.interval,intervalIntegral.integral_of_le (by norm_num),integral_Icc_eq_integral_Ioc]

theorem halve (f : ℝ → ℝ) : (∫ r in (0:ℝ)..1, f r) = ∫ y in (-1:ℝ)..1, f ((1+y)/2)/2 := by
  have := intervalIntegral.integral_comp_mul_add (a:=-1) (b:=1) f (by norm_num : (1/2:ℝ) ≠ 0) (1/2)
  rw [intervalIntegral.integral_div]
  simp only [show ∀ y : ℝ, (1+y)/2 = 1/2*y+1/2 from fun y => by ring]
  rw [this]; norm_num

/-- The divergence theorem on the triangle. -/
theorem chamberGauss : ChamberGauss := by
  intro F hF
  let g (j : Bool) (z : ℂ) : ℝ := F j z/factor z
  have fp {z : ℂ} (hz : ‖z‖ < 1) : 0 < factor z := by unfold factor; nlinarith [norm_nonneg z]
  have gs (j : Bool) {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (g j) z :=
    (hF j z hz).div (MirrorCut.Stokes.factor_smooth 1).contDiffAt (fp hz).ne'
  let D : Set (ℝ × ℝ) := {p | ‖pairing p‖ < 1}
  have SD {p : ℝ × ℝ} (hp : p ∈ S) : p ∈ D := hp.1
  let dG (j : Bool) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := (fderiv ℝ (g j) (pairing p)).comp pairL
  have field (j : Bool) : Cone.Field D (g j ∘ pairing) (dG j) := by
    refine ⟨fun p hp => ((gs j hp).differentiableAt le_rfl).hasFDerivAt.comp p pairL.hasFDerivAt,fun p hp => ContinuousAt.continuousWithinAt ?_⟩
    have : ContinuousAt (fderiv ℝ (g j)) (pairing p) := ((gs j hp).fderiv_right (m:=0) (by norm_num)).continuousAt
    have q : ContinuousAt (fun p => fderiv ℝ (g j) (pairing p)) p := this.comp (f:=pairing) pairL.continuous.continuousAt
    exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ ℝ).flip pairL).continuous.continuousAt.comp q
  have m : MapsTo (Cone.P a b) Cone.Q D := fun p hp => SD (closed_maps hp)
  have dv {p : ℝ × ℝ} (hp : p ∈ S) : Sector.weight p*divAt F (pairing p) = dG false p (1,0)+dG true p (0,1) := by
    have hz : ‖pairing p‖ < 1 := hp.1
    have f0 := fp hz
    have dF (j : Bool) := (hF j _ hz).differentiableAt le_rfl
    have q (j : Bool) (v : ℂ) : fderiv ℝ (g j) (pairing p) v = (fderiv ℝ (F j) (pairing p) v)/factor (pairing p)+F j (pairing p)*(((pairing p).re*v.re+(pairing p).im*v.im))/factor (pairing p)^2 := by
      have l : HasDerivAt (fun t : ℝ => pairing p+t • v) v 0 := Jet.affine _ v
      have z0 : pairing p = pairing p+(0:ℝ) • v := by simp
      have d1 := (dF j).hasFDerivAt.comp_hasDerivAt_of_eq 0 l z0
      have d2 : HasDerivAt (fun t : ℝ => factor (pairing p+t • v)) (-((pairing p).re*v.re+(pairing p).im*v.im)) 0 := by
        have r1 : HasDerivAt (fun t : ℝ => (pairing p).re+t*v.re) v.re 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.re).const_add (pairing p).re
        have r2 : HasDerivAt (fun t : ℝ => (pairing p).im+t*v.im) v.im 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.im).const_add (pairing p).im
        have := (((r1.pow 2).add (r2.pow 2)).const_sub 1).div_const 2
        refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
        · simp; ring
        · simp only [factor]; rw [Complex.sq_norm,Complex.normSq_apply]; simp; ring
      have d3 := d1.div d2 (by simpa using f0.ne')
      have d4 := ((gs j hz).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 l z0
      rw [d4.unique d3]; simp only [Function.comp_apply,zero_smul,add_zero]
      field_simp; ring
    have e0 : dG false p (1,0) = fderiv ℝ (g false) (pairing p) 1 := rfl
    have e1 : dG true p (0,1) = fderiv ℝ (g true) (pairing p) Complex.I := rfl
    rw [e0,e1,q,q]
    have n := norm_pair p
    change ‖pairing p‖^2 = _ at n
    have wt : Sector.weight p = 1/factor (pairing p)^2 := by
      have : 1-‖pairing p‖^2 ≠ 0 := by intro z; have := f0; unfold factor at this; rw [z] at this; norm_num at this
      rw [Sector.weight,←n,factor]; field_simp; ring
    rw [wt,divAt,rgradient,rgradient,MirrorCut.Stokes.partial_eq (dF false),MirrorCut.Stokes.partial_eq (dF true)]
    simp only [Jet.direction,Bool.false_eq_true,if_false,if_true,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
    field_simp; ring
  have left : (∫ z : Hurwitz.sector, divAt F z.val ∂faceArea) = ∫ p in Cone.Q, p.1*(dG false (Cone.P a b p) (1,0)+dG true (Cone.P a b p) (0,1))*(a p.2*b' p.2-a' p.2*b p.2) := by
    refine (Repeat.area (divAt F)).trans ?_
    rw [setIntegral_congr_fun S_compact.measurableSet fun p hp => dv hp]
    exact chamber fun p => dG false p (1,0)+dG true p (0,1)
  have right (s : Wall) (y : ℝ) : Atlas.density s y*normalAt F s y =
      ‖Slice.speed s‖/2*(g false (pt s y)*(Radial.outward s y).re+g true (pt s y)*(Radial.outward s y).im) := by
    simp only [Atlas.density,normalAt,g,div_eq_mul_inv,mul_inv]; ring
  have w0 : (∫ y in Atlas.interval, Atlas.density 0 y*normalAt F 0 y) =
      -∫ r in (0:ℝ)..1, ((g false ∘ pairing) (Cone.P a b (r,1))*b 1-(g true ∘ pairing) (Cone.P a b (r,1))*a 1) := by
    rw [wall_int,halve,←intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have p0 : pt 0 y = pairing (Cone.P a b ((1+y)/2,1)) := by
      simp only [Cone.P,side_end.1,side_end.2]
      change (edgeQ:ℂ)*geoPhase t₀*Slice.center y = _
      apply Complex.ext <;> simp [pairing,geoPhase,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Slice.center,Complex.mul_re,Complex.mul_im,Complex.div_im] <;> ring
    have o : Radial.outward 0 y = Complex.I*geoPhase t₀ := rfl
    have sp : ‖Slice.speed (0:Wall)‖ = edgeQ := by
      change ‖(edgeQ:ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [eqb.1])]
    rw [right,sp,o,p0,side_end.1,side_end.2]
    simp only [Function.comp_apply,geoPhase,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring
  have w1 : (∫ y in Atlas.interval, Atlas.density 1 y*normalAt F 1 y) =
      ∫ r in (0:ℝ)..1, ((g false ∘ pairing) (Cone.P a b (r,0))*b 0-(g true ∘ pairing) (Cone.P a b (r,0))*a 0) := by
    rw [wall_int,halve]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have p1 : pt 1 y = pairing (Cone.P a b ((1+y)/2,0)) := by
      simp only [Cone.P,side_start.1,side_start.2]
      change (edgeP:ℂ)*geoPhase 0*Slice.center y = _
      apply Complex.ext <;> simp [pairing,geoPhase,Slice.center,Complex.div_im]
      ring
    have o : Radial.outward 1 y = -Complex.I := by
      change -(Complex.I*geoPhase 0) = _
      simp [geoPhase]
    have sp : ‖Slice.speed (1:Wall)‖ = edgeP := by
      change ‖(edgeP:ℂ)‖ = _
      rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [ep.1])]
    rw [right,sp,o,p1,side_start.1,side_start.2]
    simp only [Function.comp_apply,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    ring
  have w2 : (∫ y in Atlas.interval, Atlas.density 2 y*normalAt F 2 y) =
      ∫ v in (0:ℝ)..1, ((g false ∘ pairing) (a v,b v)*b' v-(g true ∘ pairing) (a v,b v)*a' v) := by
    have sub := intervalIntegral.integral_comp_mul_deriv'' (a:=-1) (b:=1) (f:=ν) (f':=ν') (g:=fun v => (g false ∘ pairing) (a v,b v)*b' v-(g true ∘ pairing) (a v,b v)*a' v)
      (fun y _ => (ν_deriv y).continuousAt.continuousWithinAt) (fun y _ => (ν_deriv y).hasDerivWithinAt) ν'_cont.continuousOn ?_
    · rw [ν_start,ν_end] at sub
      rw [←sub,wall_int]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by norm_num)] at hy
      have sp : ‖Slice.speed (2:Wall)‖ = geoRad*angle := by
        change ‖(geoRad:ℂ)*angle‖ = _
        rw [←Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg R_pos.le angleRange.1)]
      obtain ⟨u1,u2⟩ := velocity hy
      obtain ⟨f1,f2⟩ := follow (small hy)
      simp only [Function.comp_apply]
      rw [right,sp,out_two,pt_two,f1,f2]
      linear_combination -g false (pairing (x₂ y,y₂ y))*u2+g true (pairing (x₂ y,y₂ y))*u1
    · rw [uIcc_of_le (by norm_num)]
      have im : ν '' Icc (-1) 1 ⊆ Icc 0 1 := by rintro _ ⟨y,hy,rfl⟩; exact ⟨ν_range hy,ν_le hy⟩
      have ac := HasDerivAt.continuousOn curve.da
      have bc := HasDerivAt.continuousOn curve.db
      have G (j : Bool) : ContinuousOn (fun v => (g j ∘ pairing) (a v,b v)) (Icc 0 1) := fun v hv => by
        have q : (a v,b v) ∈ D := by
          have := m (show ((1:ℝ),v) ∈ Cone.Q from ⟨⟨zero_le_one,le_rfl⟩,hv⟩)
          simpa [Cone.P] using this
        exact ContinuousAt.comp_continuousWithinAt (f:=fun v => (a v,b v)) ((field j).deriv _ q).continuousAt ((ac.prodMk bc) v hv)
      exact (((G false).mul curve.cb).sub ((G true).mul curve.ca)).mono im
  rw [left,Cone.flux curve m (field false) (field true),Fin.sum_univ_three,w0,w1,w2]; ring

#print axioms chamberGauss
end
end Klein.Gauss
