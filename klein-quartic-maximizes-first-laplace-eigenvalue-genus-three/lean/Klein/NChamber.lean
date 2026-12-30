import NPoincare
import NJets
import VPolar
import VFace

/-! # The Poincaré inequality on a chamber
In the projective model the chamber is a right triangle. A function of mean zero, or
one that vanishes on the long leg, has a Rayleigh quotient of at least ten. -/
namespace Klein.Sector
open MeasureTheory Set Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard Stability.Tiles.Triangulation.Standard.Broken Klein.Column
noncomputable section
set_option maxHeartbeats 1600000

/-- The two legs in the projective model. -/
def c : ℝ := Real.sqrt (Hurwitz.t Hurwitz.eta^2-3)
def h : ℝ := c*Real.sin t₀/Real.cos t₀

theorem cos_pos : 0 < Real.cos t₀ := by linarith [ct.1]
theorem sin_pos : 0 < Real.sin t₀ := by linarith [st.1]
theorem c_sq : c^2 = 1-4*Real.sin t₀^2 := by
  rw [c,Real.sq_sqrt,Hurwitz.radial_sq]; rw [Hurwitz.radial_sq]; nlinarith [st.1,st.2]
theorem c_pos : 0 < c := by
  refine Real.sqrt_pos.mpr ?_; rw [Hurwitz.radial_sq]; nlinarith [st.1,st.2]
theorem h_pos : 0 < h := div_pos (mul_pos c_pos sin_pos) cos_pos
theorem c_bound : c^2 ≤ 0.2471 := by rw [c_sq]; nlinarith [st.1,st.2]
theorem h_sq : h^2 ≤ 0.0574 := by
  rw [h,div_pow,mul_pow,div_le_iff₀ (pow_pos cos_pos 2)]
  have a : Real.sin t₀^2 ≤ 0.18826 := by nlinarith [st.1,st.2]
  have b : 0.8117 ≤ Real.cos t₀^2 := by nlinarith [ct.1]
  nlinarith [c_bound,sq_nonneg c,sq_nonneg (Real.sin t₀)]
theorem h_le : h ≤ c := by nlinarith [h_sq,c_pos,h_pos,show 0.24 ≤ c^2 by rw [c_sq]; nlinarith [st.1,st.2]]

def q (p : ℝ × ℝ) : ℝ := (c*p.1)^2+(h*p.2)^2
def w (p : ℝ × ℝ) : ℝ := Real.sqrt (1-q p)
/-- From the triangle to the chamber. -/
def Ψ (p : ℝ × ℝ) : ℝ × ℝ := (c*p.1/(1+w p),h*p.2/(1+w p))

theorem q_bound {p : ℝ × ℝ} (hp : p ∈ Triangle.T) : 0 ≤ q p ∧ q p ≤ 0.3045 := by
  obtain ⟨a,b,d⟩ := hp
  refine ⟨by unfold q; positivity,?_⟩
  have x : p.1^2 ≤ 1 := by nlinarith
  have y : p.2^2 ≤ 1 := by nlinarith
  unfold q; nlinarith [c_bound,h_sq,mul_le_mul_of_nonneg_left x (sq_nonneg c),mul_le_mul_of_nonneg_left y (sq_nonneg h)]
theorem w_bound {p : ℝ × ℝ} (hp : p ∈ Triangle.T) : 0.83 ≤ w p ∧ w p ≤ 1 ∧ w p^2 = 1-q p := by
  obtain ⟨a,b⟩ := q_bound hp
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num; linarith),Real.sqrt_le_one.mpr (by linarith),Real.sq_sqrt (by linarith)⟩
theorem w_nonneg (p : ℝ × ℝ) : 0 ≤ w p := Real.sqrt_nonneg _
theorem w_cont : Continuous w := by unfold w q; fun_prop
theorem Ψ_cont : Continuous Ψ := by
  have (p) : 1+w p ≠ 0 := by linarith [w_nonneg p]
  have wc := w_cont
  exact ((by fun_prop : Continuous fun p : ℝ × ℝ => c*p.1).div (by fun_prop) this).prodMk ((by fun_prop : Continuous fun p : ℝ × ℝ => h*p.2).div (by fun_prop) this)

/-- The entries of the derivative. -/
def k (p : ℝ × ℝ) : ℝ := 1/(w p*(1+w p)^2)
def aa (p : ℝ × ℝ) := c*(1/(1+w p)+(c*p.1)^2*k p)
def ab (p : ℝ × ℝ) := h*((c*p.1)*(h*p.2)*k p)
def ba (p : ℝ × ℝ) := c*((c*p.1)*(h*p.2)*k p)
def bb (p : ℝ × ℝ) := h*(1/(1+w p)+(h*p.2)^2*k p)
def dΨ (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![aa p,ab p;ba p,bb p])

theorem dw {p : ℝ × ℝ} (hp : p ∈ Triangle.T) :
    HasFDerivAt w (-(1/w p) • ((c^2*p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ+(h^2*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have wp : 0 < w p := by linarith [(w_bound hp).1]
  have f1 : HasFDerivAt (fun p : ℝ × ℝ => c*p.1) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul c
  have f2 : HasFDerivAt (fun p : ℝ × ℝ => h*p.2) (h • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd.const_mul h
  have ne : 1-((c*p.1)*(c*p.1)+(h*p.2)*(h*p.2)) ≠ 0 := by have := (q_bound hp).2; unfold q at this; nlinarith
  have := (((f1.mul f1).add (f2.mul f2)).const_sub 1).sqrt ne
  refine (this.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun p => by simp only [w,q,sq,Pi.mul_apply])
  have e : Real.sqrt (1-((c*p.1)*(c*p.1)+(h*p.2)*(h*p.2))) = w p := by simp only [w,q,sq]
  apply ContinuousLinearMap.ext; intro v
  simp [e]
  field_simp; ring

theorem hasDΨ {p : ℝ × ℝ} (hp : p ∈ Triangle.T) : HasFDerivAt Ψ (dΨ p) p := by
  have wp : 0 < w p := by linarith [(w_bound hp).1]
  have wn : 1+w p ≠ 0 := by linarith
  have f1 : HasFDerivAt (fun p : ℝ × ℝ => c*p.1) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul c
  have f2 : HasFDerivAt (fun p : ℝ × ℝ => h*p.2) (h • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd.const_mul h
  have iv : HasFDerivAt (fun p => (1+w p)⁻¹) _ p := (hasDerivAt_inv wn).comp_hasFDerivAt p ((dw hp).const_add 1)
  rw [dΨ,Matrix.toLin_finTwoProd_toContinuousLinearMap]
  refine HasFDerivAt.prodMk ?_ ?_
  · refine ((f1.mul iv).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun p => div_eq_mul_inv _ _)
    apply ContinuousLinearMap.ext; intro v
    simp [aa,ab,k]; field_simp; ring
  · refine ((f2.mul iv).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun p => div_eq_mul_inv _ _)
    apply ContinuousLinearMap.ext; intro v
    simp [ba,bb,k]; field_simp; ring

/-- The Jacobian. -/
theorem jac {p : ℝ × ℝ} (hp : p ∈ Triangle.T) : (dΨ p).det = c*h*k p := by
  obtain ⟨a,b,e⟩ := w_bound hp
  have wp : 0 < w p := by linarith
  have : (dΨ p).det = aa p*bb p-ab p*ba p := by
    rw [dΨ,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  rw [this]
  have s : (c*p.1)^2+(h*p.2)^2 = 1-w p^2 := by rw [e,q]; ring
  have : aa p*bb p-ab p*ba p = c*h*(1/(1+w p)^2+((c*p.1)^2+(h*p.2)^2)*k p/(1+w p)) := by
    simp only [aa,ab,ba,bb,one_div,←inv_pow]; ring
  rw [this,s,k]; field_simp; ring

theorem norm_Ψ {p : ℝ × ℝ} (hp : p ∈ Triangle.T) : (Ψ p).1^2+(Ψ p).2^2 = (1-w p)/(1+w p) := by
  obtain ⟨a,b,e⟩ := w_bound hp
  have : 1+w p ≠ 0 := by linarith
  have s : (c*p.1)^2+(h*p.2)^2 = 1-w p^2 := by rw [e,q]; ring
  simp only [Ψ,div_pow,←add_div]
  rw [s]; field_simp; ring

/-- The chamber as a set of pairs. -/
def S : Set (ℝ × ℝ) := {p | (⟨p.1,p.2⟩ : ℂ) ∈ Hurwitz.sector}

theorem norm_pair (p : ℝ × ℝ) : ‖(⟨p.1,p.2⟩ : ℂ)‖^2 = p.1^2+p.2^2 := by
  rw [Complex.sq_norm,Complex.normSq_mk]; ring

theorem image : Ψ '' Triangle.T = S := by
  ext y; constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨a,b,e⟩ := w_bound hp
    obtain ⟨t0,ts,s1⟩ := hp
    have wp : 0 < 1+w p := by linarith
    have n := norm_Ψ ⟨t0,ts,s1⟩
    have n1 := norm_pair (Ψ p)
    rw [n] at n1
    refine ⟨?_,?_,?_,?_⟩
    · have : ‖(⟨(Ψ p).1,(Ψ p).2⟩ : ℂ)‖^2 < 1 := by rw [n1,div_lt_one wp]; linarith
      nlinarith [norm_nonneg (⟨(Ψ p).1,(Ψ p).2⟩ : ℂ)]
    · exact div_nonneg (mul_nonneg h_pos.le t0) wp.le
    · change Real.cos t₀*(h*p.2/(1+w p)) ≤ Real.sin t₀*(c*p.1/(1+w p))
      have : Real.cos t₀*h = Real.sin t₀*c := by unfold h; field_simp [cos_pos.ne']; ring
      rw [show Real.cos t₀*(h*p.2/(1+w p)) = (Real.cos t₀*h)*p.2/(1+w p) by ring,this,show Real.sin t₀*(c*p.1/(1+w p)) = (Real.sin t₀*c)*p.1/(1+w p) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ts (mul_nonneg sin_pos.le c_pos.le)) wp.le
    · change 2*(c*p.1/(1+w p)) ≤ c*(1+‖(⟨(Ψ p).1,(Ψ p).2⟩ : ℂ)‖^2)
      rw [n1,show 1+(1-w p)/(1+w p) = 2/(1+w p) by field_simp; ring,show 2*(c*p.1/(1+w p)) = c*(2/(1+w p))*p.1 by ring]
      have : 0 ≤ c*(2/(1+w p)) := mul_nonneg c_pos.le (by positivity)
      nlinarith
  · rintro ⟨n1,y0,yx,xc⟩
    have r := norm_pair y
    rw [r] at xc
    have r1 : y.1^2+y.2^2 < 1 := by rw [←r]; nlinarith [norm_nonneg (⟨y.1,y.2⟩ : ℂ)]
    change 0 ≤ y.2 at y0
    change Real.cos t₀*y.2 ≤ Real.sin t₀*y.1 at yx
    change 2*y.1 ≤ c*(1+(y.1^2+y.2^2)) at xc
    set R := y.1^2+y.2^2 with hR
    have R0 : 0 ≤ R := by positivity
    have Rp : 0 < 1+R := by linarith
    let p : ℝ × ℝ := (2*y.1/(c*(1+R)),2*y.2/(h*(1+R)))
    have c0 := c_pos; have h0 := h_pos
    have e1 : c*p.1 = 2*y.1/(1+R) := by simp only [p]; field_simp; ring
    have e2 : h*p.2 = 2*y.2/(1+R) := by simp only [p]; field_simp; ring
    have wq : w p = (1-R)/(1+R) := by
      have : 1-q p = ((1-R)/(1+R))^2 := by
        rw [q,e1,e2,div_pow,div_pow,div_pow,←add_div,show (2*y.1)^2+(2*y.2)^2 = 4*R by rw [hR]; ring]; field_simp; ring
      rw [w,this,Real.sqrt_sq (div_nonneg (by linarith) Rp.le)]
    refine ⟨p,⟨?_,?_,?_⟩,?_⟩
    · exact div_nonneg (by linarith) (by positivity)
    · change 2*y.2/(h*(1+R)) ≤ 2*y.1/(c*(1+R))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : y.2*c ≤ y.1*h := by
        unfold h; rw [mul_div_assoc',le_div_iff₀ cos_pos]; nlinarith
      nlinarith
    · change 2*y.1/(c*(1+R)) ≤ 1
      rw [div_le_one (by positivity)]; exact xc
    · have : 1+w p = 2/(1+R) := by rw [wq]; field_simp; ring
      simp only [Ψ]; rw [this,e1,e2]; ext <;> field_simp

theorem inj : InjOn Ψ Triangle.T := by
  intro p hp p' hp' e
  have n := norm_Ψ hp; have n' := norm_Ψ hp'
  obtain ⟨a,-,-⟩ := w_bound hp; obtain ⟨a',-,-⟩ := w_bound hp'
  rw [e,n',div_eq_div_iff (by linarith) (by linarith)] at n
  have ww : w p = w p' := by linarith
  have e1 : c*p.1/(1+w p) = c*p'.1/(1+w p') := congrArg Prod.fst e
  have e2 : h*p.2/(1+w p) = h*p'.2/(1+w p') := congrArg Prod.snd e
  rw [ww] at e1 e2
  have wn : 1+w p' ≠ 0 := by linarith
  exact Prod.ext (mul_left_cancel₀ c_pos.ne' ((div_left_inj' wn).mp e1)) (mul_left_cancel₀ h_pos.ne' ((div_left_inj' wn).mp e2))

/-- Integrals over the chamber, on the triangle. -/
theorem transport (F : ℝ × ℝ → ℝ) : (∫ y in S, F y) = ∫ p in Triangle.T, c*h*k p*F (Ψ p) := by
  rw [←image,integral_image_eq_integral_abs_det_fderiv_smul volume Triangle.T_closed.measurableSet (fun p hp => (hasDΨ hp).hasFDerivWithinAt) inj]
  refine setIntegral_congr_fun Triangle.T_closed.measurableSet fun p hp => ?_
  have : 0 < w p := by linarith [(w_bound hp).1]
  simp only [smul_eq_mul]
  rw [jac hp,abs_of_nonneg]
  have := c_pos; have := h_pos
  unfold k; positivity

/-! ### The inequality -/
variable {g : ℝ × ℝ → ℝ}

def gx (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) := fderiv ℝ g y (1,0)
def gy (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) := fderiv ℝ g y (0,1)
def v (g : ℝ × ℝ → ℝ) (s t : ℝ) := g (Ψ (s,t))
def v₁ (g : ℝ × ℝ → ℝ) (s t : ℝ) := aa (s,t)*gx g (Ψ (s,t))+ba (s,t)*gy g (Ψ (s,t))
def v₂ (g : ℝ × ℝ → ℝ) (s t : ℝ) := ab (s,t)*gx g (Ψ (s,t))+bb (s,t)*gy g (Ψ (s,t))

theorem gx_cont (C : ContDiff ℝ 1 g) : Continuous (gx g) := (C.continuous_fderiv le_rfl).clm_apply continuous_const
theorem gy_cont (C : ContDiff ℝ 1 g) : Continuous (gy g) := (C.continuous_fderiv le_rfl).clm_apply continuous_const
theorem k_cont : ContinuousOn k Triangle.T := by
  have := w_cont
  refine continuousOn_const.div (by fun_prop) fun p hp => ?_
  have : 0 < w p := by linarith [(w_bound hp).1]
  positivity
theorem inv_cont : ContinuousOn (fun p => 1/(1+w p)) Triangle.T := by
  have := w_cont
  exact continuousOn_const.div (by fun_prop) fun p _ => by linarith [w_nonneg p]

theorem split (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a,b) = a*L (1,0)+b*L (0,1) := by
  have : ((a,b) : ℝ × ℝ) = a • (1,0)+b • (0,1) := by simp
  rw [this,map_add,map_smul,map_smul]; rfl

theorem smooth (C : ContDiff ℝ 1 g) : Triangle.Smooth (v g) (v₁ g) (v₂ g) := by
  have cx := (gx_cont C).comp Ψ_cont; have cy := (gy_cont C).comp Ψ_cont
  have kc := k_cont; have ic := inv_cont
  have key (s t : ℝ) (m : (s,t) ∈ Triangle.T) : HasFDerivAt (fun p => g (Ψ p)) ((fderiv ℝ g (Ψ (s,t))).comp (dΨ (s,t))) (s,t) :=
    ((C.differentiable le_rfl _).hasFDerivAt).comp _ (hasDΨ m)
  refine ⟨C.continuous.comp Ψ_cont,?_,?_,fun s t m => ?_,fun s t m => ?_⟩
  · unfold v₁ aa ba
    exact ((continuousOn_const.mul (ic.add ((by fun_prop : Continuous fun p : ℝ × ℝ => (c*p.1)^2).continuousOn.mul kc))).mul cx.continuousOn).add
      ((continuousOn_const.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => c*p.1*(h*p.2)).continuousOn.mul kc)).mul cy.continuousOn)
  · unfold v₂ ab bb
    exact ((continuousOn_const.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => c*p.1*(h*p.2)).continuousOn.mul kc)).mul cx.continuousOn).add
      ((continuousOn_const.mul (ic.add ((by fun_prop : Continuous fun p : ℝ × ℝ => (h*p.2)^2).continuousOn.mul kc))).mul cy.continuousOn)
  · have := (key s t m).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    refine this.congr_deriv ?_
    change fderiv ℝ g (Ψ (s,t)) (dΨ (s,t) (1,0)) = _
    rw [show dΨ (s,t) (1,0) = (aa (s,t),ba (s,t)) by simp [dΨ,Matrix.toLin_finTwoProd_toContinuousLinearMap],split]; rfl
  · have := (key s t m).comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    refine this.congr_deriv ?_
    change fderiv ℝ g (Ψ (s,t)) (dΨ (s,t) (0,1)) = _
    rw [show dΨ (s,t) (0,1) = (ab (s,t),bb (s,t)) by simp [dΨ,Matrix.toLin_finTwoProd_toContinuousLinearMap],split]; rfl

/-- The slopes in the two models. -/
theorem slopes {p : ℝ × ℝ} (hp : p ∈ Triangle.T) (a b : ℝ) :
    ((aa p*a+ba p*b)/c)^2+((ab p*a+bb p*b)/h)^2 ≤ (1/0.83)*(k p*(a^2+b^2)) := by
  obtain ⟨l,u,e⟩ := w_bound hp
  have s : (c*p.1)^2+(h*p.2)^2 = 1-w p^2 := by rw [e,q]; ring
  have c0 := c_pos.ne'; have h0 := h_pos.ne'
  have e1 : (aa p*a+ba p*b)/c = a/(1+w p)+(c*p.1)*k p*((c*p.1)*a+(h*p.2)*b) := by simp only [aa,ba]; field_simp; ring
  have e2 : (ab p*a+bb p*b)/h = b/(1+w p)+(h*p.2)*k p*((c*p.1)*a+(h*p.2)*b) := by simp only [ab,bb]; field_simp; ring
  rw [e1,e2]
  generalize c*p.1 = X at *; generalize h*p.2 = Y at *
  have wp : 0 < w p := by linarith
  set ω := w p
  have kk : k p = 1/(ω*(1+ω)^2) := rfl
  -- the radial direction is stretched most
  have total : (a/(1+ω)+X*k p*(X*a+Y*b))^2+(b/(1+ω)+Y*k p*(X*a+Y*b))^2 =
      (a^2+b^2)/(1+ω)^2+(X*a+Y*b)^2*(2*k p/(1+ω)+k p^2*(X^2+Y^2)) := by simp only [div_eq_mul_inv,←inv_pow]; ring
  have t2 : 2*k p/(1+ω)+k p^2*(X^2+Y^2) = 1/(ω^2*(1+ω)^2) := by rw [s,kk]; field_simp; ring
  have cs : (X*a+Y*b)^2 ≤ (1-ω^2)*(a^2+b^2) := by rw [←s]; nlinarith [sq_nonneg (X*b-Y*a)]
  rw [total,t2]
  have : (X*a+Y*b)^2*(1/(ω^2*(1+ω)^2)) ≤ (1-ω^2)*(a^2+b^2)*(1/(ω^2*(1+ω)^2)) := mul_le_mul_of_nonneg_right cs (by positivity)
  refine (add_le_add_left this _).trans ?_
  have f : (a^2+b^2)/(1+ω)^2+(1-ω^2)*(a^2+b^2)*(1/(ω^2*(1+ω)^2)) = 1/ω*(k p*(a^2+b^2)) := by rw [kk]; field_simp; ring
  rw [f]
  refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) l) ?_
  rw [kk]; positivity

def weight (y : ℝ × ℝ) : ℝ := 4/(1-(y.1^2+y.2^2))^2

theorem weight_Ψ {p : ℝ × ℝ} (hp : p ∈ Triangle.T) : 0 ≤ c*h*k p*weight (Ψ p) ∧ c*h*k p*weight (Ψ p) ≤ c*h*(1/0.83^3) := by
  obtain ⟨l,u,-⟩ := w_bound hp
  have wp : 0 < w p := by linarith
  have ch : 0 < c*h := mul_pos c_pos h_pos
  have e : k p*weight (Ψ p) = 1/w p^3 := by
    rw [weight,norm_Ψ hp,show 1-(1-w p)/(1+w p) = 2*w p/(1+w p) by field_simp; ring,k]; field_simp; ring
  rw [mul_assoc,e]
  refine ⟨by positivity,mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l 3)) ch.le⟩

theorem weight_cont : ContinuousOn weight S := by
  refine continuousOn_const.div (by fun_prop) fun y hy => ?_
  have : y.1^2+y.2^2 < 1 := by rw [←norm_pair]; nlinarith [norm_nonneg (⟨y.1,y.2⟩ : ℂ),hy.1]
  exact pow_ne_zero 2 (by linarith)

theorem S_compact : IsCompact S := by rw [←image]; exact Triangle.T_compact.image Ψ_cont

theorem mass_le (C : Continuous g) :
    (∫ y in S, weight y*g y^2) ≤ c*h*(1/0.83^3)*∫ p in Triangle.T, v g p.1 p.2^2 := by
  rw [transport,←integral_const_mul]
  have cc : ContinuousOn (fun p => c*h*k p*(weight (Ψ p)*g (Ψ p)^2)) Triangle.T :=
    (continuousOn_const.mul k_cont).mul ((weight_cont.comp Ψ_cont.continuousOn (fun p hp => image ▸ mem_image_of_mem Ψ hp)).mul ((C.comp Ψ_cont).pow 2).continuousOn)
  refine setIntegral_mono_on (cc.integrableOn_compact Triangle.T_compact)
    ((continuous_const.mul ((C.comp Ψ_cont).pow 2)).continuousOn.integrableOn_compact Triangle.T_compact) Triangle.T_closed.measurableSet fun p hp => ?_
  have := mul_le_mul_of_nonneg_right (weight_Ψ hp).2 (sq_nonneg (g (Ψ p)))
  change c*h*k p*(weight (Ψ p)*g (Ψ p)^2) ≤ c*h*(1/0.83^3)*g (Ψ p)^2
  linarith

def energy (g : ℝ × ℝ → ℝ) := ∫ y in S, (gx g y^2+gy g y^2)

theorem energy_nonneg : 0 ≤ energy g := integral_nonneg fun _ => by positivity

theorem slopes_le (C : ContDiff ℝ 1 g) :
    (∫ p in Triangle.T, (v₁ g p.1 p.2/c)^2)+(∫ p in Triangle.T, (v₂ g p.1 p.2/h)^2) ≤ 1/0.83/(c*h)*energy g := by
  have s := smooth C
  have i1 := ((s.first.div_const c).pow 2).integrableOn_compact (μ:=volume) Triangle.T_compact
  have i2 := ((s.second.div_const h).pow 2).integrableOn_compact (μ:=volume) Triangle.T_compact
  have ch := mul_pos c_pos h_pos
  have cx := (gx_cont C).comp Ψ_cont; have cy := (gy_cont C).comp Ψ_cont
  rw [←integral_add i1 i2,energy,transport,←integral_const_mul]
  refine setIntegral_mono_on (i1.add i2) ?_ Triangle.T_closed.measurableSet fun p hp => ?_
  · exact (continuousOn_const.mul ((continuousOn_const.mul k_cont).mul ((cx.pow 2).add (cy.pow 2)).continuousOn)).integrableOn_compact Triangle.T_compact
  · refine (slopes hp _ _).trans (le_of_eq ?_)
    field_simp; ring

/-- A function of mean zero. -/
theorem neumann (C : ContDiff ℝ 1 g) (m : (∫ y in S, weight y*g y) = 0) :
    (∫ y in S, weight y*g y^2) ≤ energy g/10 := by
  obtain ⟨κ,hκ⟩ := (smooth C).poincare
  have s := smooth C
  have ch := mul_pos c_pos h_pos
  have i0 := weight_cont.integrableOn_compact (μ:=volume) S_compact
  have i1 := (weight_cont.mul C.continuous.continuousOn).integrableOn_compact (μ:=volume) S_compact
  have i2 := (weight_cont.mul (C.continuous.pow 2).continuousOn).integrableOn_compact (μ:=volume) S_compact
  have shift : (∫ y in S, weight y*g y^2) ≤ ∫ y in S, weight y*(g y-κ)^2 := by
    have : (∫ y in S, weight y*(g y-κ)^2) = (∫ y in S, weight y*g y^2)-2*κ*(∫ y in S, weight y*g y)+κ^2*∫ y in S, weight y := by
      have a1 : (∫ y in S, (weight y*g y^2-2*κ*(weight y*g y))) = _ := integral_sub i2 (i1.const_mul (2*κ))
      have a2 : (∫ y in S, ((weight y*g y^2-2*κ*(weight y*g y))+κ^2*weight y)) = _ := integral_add (i2.sub (i1.const_mul (2*κ))) (i0.const_mul (κ^2))
      rw [←integral_const_mul,←integral_const_mul]
      refine Eq.trans ?_ (a2.trans (congrArg (·+_) a1))
      exact integral_congr_ae (.of_forall fun y => by ring)
    rw [this,m]
    have : 0 ≤ ∫ y in S, weight y := integral_nonneg fun y => by unfold weight; positivity
    nlinarith [mul_nonneg (sq_nonneg κ) this]
  have a := mass_le (g:=fun y => g y-κ) (C.continuous.sub continuous_const)
  have b := slopes_le C
  simp only [div_pow] at b
  rw [integral_div,integral_div] at b
  have E := energy_nonneg (g:=g)
  set I1 := ∫ p in Triangle.T, v₁ g p.1 p.2^2
  set I2 := ∫ p in Triangle.T, v₂ g p.1 p.2^2
  have I2p : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
  have c0 := c_pos; have h0 := h_pos
  have b2 : I1+I2 ≤ c^2*(1/0.83/(c*h)*energy g) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (sq_nonneg c))
    have : I2 ≤ c^2*(I2/h^2) := by
      rw [mul_div_assoc',le_div_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ h0.le h_le 2]
    have e : c^2*(I1/c^2) = I1 := by field_simp
    rw [mul_add,e]; linarith
  refine shift.trans (a.trans ?_)
  have d := mul_le_mul_of_nonneg_left (hκ.trans (div_le_div_of_nonneg_right b2 (by norm_num : (0:ℝ) ≤ 8))) (by positivity : 0 ≤ c*h*(1/0.83^3))
  refine d.trans ?_
  have : c*h*(1/0.83^3)*(c^2*(1/0.83/(c*h)*energy g)/8) = c^2*(1/0.83^4/8)*energy g := by field_simp; ring
  rw [this,show energy g/10 = 1/10*energy g by ring]
  refine mul_le_mul_of_nonneg_right ?_ E
  have := c_bound
  norm_num at *; linarith

/-- A function that vanishes on the long leg. -/
theorem dirichlet (C : ContDiff ℝ 1 g) (z : ∀ x, 0 ≤ x → x < 0.4 → g (x,0) = 0) :
    (∫ y in S, weight y*g y^2) ≤ energy g/10 := by
  have a := mass_le (g:=g) C.continuous
  have c0 := c_pos; have h0 := h_pos
  have d := (smooth C).dirichlet fun s s0 s1 => by
    have m : (s,(0:ℝ)) ∈ Triangle.T := ⟨le_rfl,s0,s1⟩
    have := (w_bound m).1
    have e : Ψ (s,0) = (c*s/(1+w (s,0)),0) := by simp [Ψ]
    rw [v,e]
    refine z _ (by have := w_nonneg (s,0); positivity) ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [c_bound]
  have b := slopes_le C
  simp only [div_pow] at b
  rw [integral_div,integral_div] at b
  have E := energy_nonneg (g:=g)
  set I1 := ∫ p in Triangle.T, v₁ g p.1 p.2^2
  set I2 := ∫ p in Triangle.T, v₂ g p.1 p.2^2
  have I1p : 0 ≤ I1 := integral_nonneg fun _ => sq_nonneg _
  have b2 : I2 ≤ h^2*(1/0.83/(c*h)*energy g) := by
    have : I2/h^2 ≤ 1/0.83/(c*h)*energy g := by linarith [div_nonneg I1p (sq_nonneg c)]
    rw [div_le_iff₀ (by positivity)] at this; linarith
  refine a.trans ?_
  have d := mul_le_mul_of_nonneg_left (d.trans (div_le_div_of_nonneg_right b2 (by norm_num : (0:ℝ) ≤ 2))) (by positivity : 0 ≤ c*h*(1/0.83^3))
  refine d.trans ?_
  have : c*h*(1/0.83^3)*(h^2*(1/0.83/(c*h)*energy g)/2) = h^2*(1/0.83^4/2)*energy g := by field_simp; ring
  rw [this,show energy g/10 = 1/10*energy g by ring]
  refine mul_le_mul_of_nonneg_right ?_ E
  have := h_sq
  norm_num at *; linarith

#print axioms neumann
#print axioms dirichlet
end
end Klein.Sector
