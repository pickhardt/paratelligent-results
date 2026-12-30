import NGradient
import NTube

/-! # Heights above a geodesic
A line in the plane has a unit normal, and the product with it is the hyperbolic
sine of the signed distance. The signed distance has unit gradient, so all these
functions satisfy one Lipschitz bound. A normal ray that starts on one line and
is nearest to it at some time is strictly nearest at every earlier time. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Real (sinh cosh)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable (S : SurfaceGroup)

/-- The hyperbolic sine of the signed distance from the line with normal `N`. -/
def rise (N p : Space) : ℝ := -lor N p

/-- The signed distance in the coordinates of the plane. -/
def reach (N : Space) (p : V) : ℝ := Real.arsinh (rise N (S.plane p).val)

theorem sinh_reach (N : Space) (p : V) : Real.sinh (reach S N p) = rise N (S.plane p).val := Real.sinh_arsinh _

theorem rise_form {N : Space} (hN : lor N N = -1) : ∃ α β γ : ℝ, β^2+γ^2 = 1+α^2 ∧
    ∀ p : V, rise N (S.plane p).val = α*time p+β*p.1+γ*p.2 := by
  have hF := S.F_lorentz (Homology.origin S)
  let M := (S.F (Homology.origin S)).symm N
  have hM : lor M M = -1 := by rw [hF.symm.inner,hN]
  refine ⟨-M.1,M.2.1,M.2.2,?_,fun p => ?_⟩
  · simp only [lor,Lifted.dot] at hM; linarith
  · change -lor N (S.F _ (time p,p)) = _
    have : lor N (S.F (Homology.origin S) (time p,p)) = lor M (time p,p) := by
      rw [←hF.inner M,(S.F _).apply_symm_apply]
    rw [this]; simp only [lor,Lifted.dot]; ring


theorem time_deriv (p : V) : HasFDerivAt (time : V → ℝ)
    ((p.1/time p) • ContinuousLinearMap.fst ℝ ℝ ℝ+(p.2/time p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have t := (SurfaceGroup.time_upper p).2
  have a : HasFDerivAt (fun q : V => q.1^2) ((2*p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    simpa using this
  have b : HasFDerivAt (fun q : V => q.2^2) ((2*p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have := (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    simpa using this
  have q := time_square p
  have t' : time p ≠ 0 := t.ne'
  have c := ((a.add b).const_add 1).sqrt (by rw [←q]; exact pow_ne_zero 2 t')
  have e : (time : V → ℝ) = fun q : V => √(1+(q.1^2+q.2^2)) := by
    funext q; rw [←time_square,Real.sqrt_sq (SurfaceGroup.time_upper q).2.le]
  have r : √(1+(p.1^2+p.2^2)) = time p := (congrFun e p).symm
  rw [r] at c
  rw [e]
  convert c using 1
  rw [←e]
  ext <;> (simp; field_simp; ring)

theorem reach_deriv {N : Space} (hN : lor N N = -1) (p : V) :
    ∃ L : Covector, HasFDerivAt (reach S N) L p ∧ cometric p L L = 1 := by
  obtain ⟨α,β,γ,h,f⟩ := rise_form S hN
  have t := (SurfaceGroup.time_upper p).2.ne'
  change time p ≠ 0 at t
  have q := time_square p
  have d : HasFDerivAt (fun p : V => rise N (S.plane p).val)
      (α • ((p.1/time p) • ContinuousLinearMap.fst ℝ ℝ ℝ+(p.2/time p) • ContinuousLinearMap.snd ℝ ℝ ℝ)+
        β • ContinuousLinearMap.fst ℝ ℝ ℝ+γ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    rw [show (fun p : V => rise N (S.plane p).val) = _ from funext f]
    exact (((time_deriv p).const_mul α).add (hasFDerivAt_fst.const_mul β)).add (hasFDerivAt_snd.const_mul γ)
  have k := (Real.hasDerivAt_arsinh (rise N (S.plane p).val)).comp_hasFDerivAt p d
  refine ⟨_,k,?_⟩
  rw [cometric_smul,cometric_symm,cometric_smul,f p]
  set w := α*time p+β*p.1+γ*p.2
  have s : (√(1+w^2))⁻¹*(√(1+w^2))⁻¹*(1+w^2) = 1 := by
    have g : (0:ℝ) < 1+w^2 := by positivity
    rw [←mul_inv,Real.mul_self_sqrt g.le,inv_mul_cancel₀ g.ne']
  have c : cometric p
      (α • ((p.1/time p) • ContinuousLinearMap.fst ℝ ℝ ℝ+(p.2/time p) • ContinuousLinearMap.snd ℝ ℝ ℝ)+
        β • ContinuousLinearMap.fst ℝ ℝ ℝ+γ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (α • ((p.1/time p) • ContinuousLinearMap.fst ℝ ℝ ℝ+(p.2/time p) • ContinuousLinearMap.snd ℝ ℝ ℝ)+
        β • ContinuousLinearMap.fst ℝ ℝ ℝ+γ • ContinuousLinearMap.snd ℝ ℝ ℝ) = 1+w^2 := by
    simp [cometric]
    have u : p.1*(α*(p.1/time p)+β)+p.2*(α*(p.2/time p)+γ) = w-α/time p := by
      simp only [w]; field_simp; linear_combination -α*q
    have v : (α*(p.1/time p)+β)*(α*(p.1/time p)+β)+(α*(p.2/time p)+γ)*(α*(p.2/time p)+γ) =
        α^2*(1-1/time p^2)+2*α*(w-α*time p)/time p+(1+α^2) := by
      have j := inv_mul_cancel₀ t
      simp only [w,div_eq_mul_inv,one_mul,←inv_pow]
      linear_combination h-α^2*(time p)⁻¹^2*q+α^2*((time p)⁻¹*time p+1)*j
    rw [u,v]; field_simp; ring
  rw [c,←mul_assoc,s]

theorem cometric_small {p : V} {L : Covector} (h : cometric p L L ≤ 1) : ‖L‖ ≤ 2 := by
  have k : L (1,0)*L (1,0)+L (0,1)*L (0,1) ≤ 1 := by
    unfold cometric at h
    linarith [mul_self_nonneg (p.1*L (1,0)+p.2*L (0,1))]
  have a : |L (1,0)| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by linarith [mul_self_nonneg (L (0,1))])
  have b : |L (0,1)| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by linarith [mul_self_nonneg (L (1,0))])
  refine L.opNorm_le_bound (by norm_num) fun v => ?_
  rw [covector_apply,Real.norm_eq_abs]
  have m := norm_fst_le v
  have n := norm_snd_le v
  rw [Real.norm_eq_abs] at m n
  calc _ ≤ |v.1| * |L (1,0)|+|v.2| * |L (0,1)| := by rw [←abs_mul,←abs_mul]; exact abs_add _ _
    _ ≤ ‖v‖*1+‖v‖*1 := by gcongr
    _ = _ := by ring

/-- One Lipschitz bound for all lines. -/
theorem reach_lipschitz {N : Space} (hN : lor N N = -1) : LipschitzWith 2 (reach S N) := by
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun p => ?_) fun p => ?_
  · obtain ⟨L,h,_⟩ := reach_deriv S hN p
    exact h.differentiableAt
  · obtain ⟨L,h,c⟩ := reach_deriv S hN p
    rw [h.fderiv]
    exact cometric_small c.le

/-! ### Coordinates of the lifted geodesics -/
variable {S} {l : ℕ → ℝ} (G : Geodesics S l)

theorem spot_upper (x s : ℝ) : upper (√(1+x^2)*cosh s,√(1+x^2)*sinh s,x) := by
  have r : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  refine ⟨?_,mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.cosh_pos s)⟩
  simp only [lor,Lifted.dot]
  linear_combination (Real.cosh s^2-Real.sinh s^2)*r+(1+x^2)*Real.cosh_sq_sub_sinh_sq s

/-- The point at signed distance `arsinh x` from the point `s` of the lifted geodesic. -/
def spot (i : ℕ) (x s : ℝ) : Sky := ⟨G.pose i (√(1+x^2)*cosh s,√(1+x^2)*sinh s,x),((G.posed i).time _).mpr (spot_upper x s)⟩

def normal (i : ℕ) : Space := G.pose i (0,0,1)

theorem normal_unit (i : ℕ) : lor (normal G i) (normal G i) = -1 := by
  rw [normal,(G.posed i).inner]; norm_num [lor,Lifted.dot]

/-- The signed height of a point above the `i`-th lifted geodesic. -/
def height (i : ℕ) (v : Sky) : ℝ := rise (normal G i) v.val

theorem height_spot (i : ℕ) (x s : ℝ) : height G i (spot G i x s) = x := by
  change -lor (G.pose i _) (G.pose i _) = x
  rw [(G.posed i).inner]; simp [lor,Lifted.dot]

theorem spot_zero (i : ℕ) (s : ℝ) : spot G i 0 s = G.lift i s := by
  apply Subtype.ext
  change G.pose i _ = G.pose i _
  congr 1; simp [ray]

theorem spot_onto (i : ℕ) (v : Sky) : ∃ s, spot G i (height G i v) s = v := by
  set x := height G i v with hx
  let w := (G.pose i).symm v.val
  have hw : upper w := ((G.posed i).symm.time _).mpr v.property
  have third : w.2.2 = x := by
    rw [hx]; change _ = -lor (G.pose i _) v.val
    rw [show v.val = G.pose i w from ((G.pose i).apply_symm_apply _).symm,(G.posed i).inner]
    simp [lor,Lifted.dot]
  have r : √(1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have p : 0 < √(1+x^2) := Real.sqrt_pos.mpr (by positivity)
  have u := hw.1
  simp only [lor,Lifted.dot] at u
  rw [third] at u
  let s := Real.arsinh (w.2.1/√(1+x^2))
  have hs : √(1+x^2)*sinh s = w.2.1 := by
    change _*sinh (Real.arsinh _) = _
    rw [Real.sinh_arsinh,mul_div_cancel₀ _ p.ne']
  have hc : √(1+x^2)*cosh s = w.1 := by
    apply (sq_eq_sq₀ (by positivity) hw.2.le).mp
    rw [mul_pow,Real.cosh_sq,mul_add,←mul_pow,hs,r]; linarith
  refine ⟨s,Subtype.ext ?_⟩
  change G.pose i _ = _
  rw [hs,hc,←third]
  exact (G.pose i).apply_symm_apply _

theorem spot_shift (i : ℕ) (n : ℤ) (x s : ℝ) : G.axis i^n • spot G i x s = spot G i x (s+n*l i) := by
  apply Subtype.ext
  change ((G.axis i)^n).val (G.pose i _) = G.pose i _
  rw [G.shift_pow]; congr 1
  simp only [boost,Real.cosh_add,Real.sinh_add]
  ext <;> simp <;> ring

theorem height_shift (i : ℕ) (n : ℤ) (v : Sky) : height G i (G.axis i^n • v) = height G i v := by
  obtain ⟨s,h⟩ := spot_onto G i v
  rw [←h,spot_shift,height_spot,height_spot]

theorem spot_inj {i : ℕ} {x y s t : ℝ} (h : spot G i x s = spot G i y t) : x = y ∧ s = t := by
  have e : x = y := by rw [←height_spot G i x s,h,height_spot]
  subst e
  refine ⟨rfl,?_⟩
  have k := (G.pose i).injective (congrArg Subtype.val h)
  have p : 0 < √(1+x^2) := Real.sqrt_pos.mpr (by positivity)
  have a : √(1+x^2)*sinh s = √(1+x^2)*sinh t := congrArg (fun z => z.2.1) k
  exact Real.sinh_injective (mul_left_cancel₀ p.ne' a)

theorem spot_cont (i : ℕ) : Continuous fun p : V => spot G i p.1 p.2 := by
  refine Continuous.subtype_mk ((G.pose i).continuous.comp ?_) _
  have a : Continuous fun p : V => √(1+p.1^2) := by fun_prop
  exact (a.mul (Real.continuous_cosh.comp continuous_snd)).prodMk ((a.mul (Real.continuous_sinh.comp continuous_snd)).prodMk continuous_fst)

/-! ### Normal rays -/

/-- A line that misses the foot of a normal ray stays farther away than the foot
as long as the foot was nearest at a later time. -/
theorem ray_star {a b x y : ℝ} (ha : a ≠ 0) (hb : b^2 ≤ 1+a^2) (hx : 0 < x) (hy : x < y)
    (h : y ≤ |a*√(1+y^2)+b*y|) : x < |a*√(1+x^2)+b*x| := by
  wlog pos : 0 < a generalizing a b
  · have := this (a := -a) (b := -b) (neg_ne_zero.mpr ha) (by rwa [neg_sq,neg_sq])
      (by rwa [show -a*√(1+y^2)+-b*y = -(a*√(1+y^2)+b*y) by ring,abs_neg])
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp pos) ha))
    rwa [show -a*√(1+x^2)+-b*x = -(a*√(1+x^2)+b*x) by ring,abs_neg] at this
  have py : 0 < y := hx.trans hy
  set X := √(1+x^2) with hX
  set Y := √(1+y^2) with hY
  have X2 : X^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have Y2 : Y^2 = 1+y^2 := Real.sq_sqrt (by positivity)
  have X0 : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have Y0 : 0 < Y := Real.sqrt_pos.mpr (by positivity)
  have ord : x*Y < y*X := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,X2,Y2]; nlinarith
  rcases le_abs.mp h with g|g
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    -- the product with y is positive
    have k : 0 < y*(a*X+b*x-x) := by nlinarith [mul_pos pos (sub_pos.mpr ord),mul_le_mul_of_nonneg_left g hx.le]
    linarith [(mul_pos_iff_of_pos_left py).mp k]
  · exfalso
    have yY : y < Y := by apply lt_of_pow_lt_pow_left₀ 2 Y0.le; rw [Y2]; linarith
    have c : a*Y < -(b+1)*y := by
      rcases lt_or_eq_of_le (show a*Y ≤ -(b+1)*y by linarith) with q|q
      · exact q
      · exfalso
        have : a*Y+y = -b*y := by linarith
        have r : (a*Y+y)^2 ≤ (1+a^2)*y^2 := by rw [this,mul_pow,neg_sq]; gcongr
        nlinarith [mul_pos pos (mul_pos Y0 py),mul_pos pos pos]
    have : (a*Y+y)^2 < (1+a^2)*y^2 := by
      refine lt_of_lt_of_le (b := (-b*y)^2) (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)) ?_
      rw [mul_pow,neg_sq]; gcongr
    nlinarith [mul_pos pos (mul_pos Y0 py),mul_pos pos pos]

/-- The height of a normal ray above another line. -/
theorem rise_spot (i : ℕ) {M : Space} (hM : lor M M = -1) (s : ℝ) :
    ∃ b, b^2 ≤ 1+rise M (G.lift i s).val^2 ∧ ∀ x, rise M (spot G i x s).val = rise M (G.lift i s).val*√(1+x^2)+b*x := by
  let N := (G.pose i).symm M
  have hN : lor N N = -1 := by rw [(G.posed i).symm.inner,hM]
  have k (z : Space) : lor M (G.pose i z) = lor N z := by
    rw [←(G.posed i).inner N,(G.pose i).apply_symm_apply]
  have u : rise M (G.lift i s).val = -(N.1*cosh s-N.2.1*sinh s) := by
    change -lor M (G.pose i _) = _
    rw [k]; simp only [lor,Lifted.dot,ray]; ring
  refine ⟨N.2.2,?_,fun x => ?_⟩
  · rw [u]
    simp only [lor,Lifted.dot] at hN
    have c := Real.cosh_sq_sub_sinh_sq s
    nlinarith [sq_nonneg (N.1*sinh s-N.2.1*cosh s),
      show (N.1*cosh s-N.2.1*sinh s)^2-(N.1*sinh s-N.2.1*cosh s)^2 = N.1^2-N.2.1^2 by linear_combination (N.1^2-N.2.1^2)*c]
  · rw [u]
    change -lor M (G.pose i _) = _
    rw [k]; simp only [lor,Lifted.dot]; ring

#print axioms reach_lipschitz
#print axioms ray_star
#print axioms rise_spot
end
end Klein.Fuchs
