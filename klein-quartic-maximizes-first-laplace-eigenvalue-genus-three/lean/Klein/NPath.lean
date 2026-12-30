import NQuad
import QGMove

/-! # The exact transformation law
A quadratic differential is evaluated on the velocity of a path. The value
depends only on the path on the surface, and a symmetry of the quartic
transforms the six values by the explicit matrices, with a complex conjugation
for the reflections. This gives the traces along the 21 curves. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut Klein.Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Fano Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

/-- A path in the half-plane with a velocity at a time. -/
def Runs (W : ℝ → ℍ) (a : ℂ) (t : ℝ) : Prop := HasDerivAt (fun s => (W s : ℂ)) a t

/-- The denominator squared of the derivative. -/
def rate (g : SL(2,ℝ)) (w : ℂ) : ℂ := 1/((g.val 1 0 : ℝ)*w+(g.val 1 1 : ℝ))^2

theorem Runs.act {W : ℝ → ℍ} {a : ℂ} {t : ℝ} (h : Runs W a t) (g : SL(2,ℝ)) :
    Runs (fun s => g • W s) (rate g (W t)*a) t := by
  have d := (frac_deriv g (W t).im_pos).comp_of_eq t h rfl
  refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  exact act_frac g (W s)

/-- Reflecting a tangent vector. -/
def turned (b : Bool) (a : ℂ) : ℂ := if b then a else -conj a

theorem Runs.flip {W : ℝ → ℍ} {a : ℂ} {t : ℝ} (h : Runs W a t) (b : Bool) :
    Runs (fun s => flipBy b (W s)) (turned b a) t := by
  cases b
  · exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).neg
  · exact h

theorem Runs.cont {W : ℝ → ℍ} {a : ℂ} {t : ℝ} (h : Runs W a t) : ContinuousAt W t :=
  UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr h.continuousAt

section Paths
variable {u : UpperUniformization} {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

include ref in
/-- The value on a velocity depends only on the path on the surface. -/
theorem path_form (c : Fin 6 → ℂ) {W V : ℝ → ℍ} {t : ℝ} {a b : ℂ} (hW : Runs W a t) (hV : Runs V b t)
    (e : ∀ᶠ s in 𝓝 t, coverMap u (W s) = coverMap u (V s)) :
    form u c (W t)*a^2 = form u c (V t)*b^2 := by
  obtain ⟨m,hm,k⟩ := (u.exact_periods (W t).im_pos (V t).im_pos).mp e.self_of_nhds
  have hm0 := hm
  rw [KSV.same] at hm
  let g : SL(2,ℝ) := ⟨m,hm.1⟩
  have gz : g • W t = V t := UpperHalfPlane.ext ((act_frac g _).trans k)
  have hG := hW.act g
  have eq : ∀ᶠ s in 𝓝 t, g • W s = V s := by
    have c1 : ContinuousAt (fun s => dist (g • W s) (V s)) t := hG.cont.dist hV.cont
    have c2 : ∀ᶠ s in 𝓝 t, dist (g • W s) (V s) < 1 := by
      apply c1.eventually (gt_mem_nhds _)
      change dist (g • W t) (V t) < 1
      rw [gz,dist_self]; norm_num
    filter_upwards [e,c2] with s h1 h2
    refine coverMap_apart u ref ?_ h2
    refine (Eq.trans ?_ h1)
    change u.p ((g • W s : ℍ):ℂ) = u.p (W s)
    rw [act_frac]
    exact u.periods m hm0 _ (W s).im_pos
  have d : rate g (W t)*a = b := (hG.congr_of_eventuallyEq
    (eq.mono fun s h => congrArg (fun z : ℍ => (z:ℂ)) h.symm)).unique hV
  have f := form_deck u c (Or.inl hm : g ∈ signed) (W t).im_pos
  rw [←f,←d,←gz,act_frac,rate]
  ring

/-- A path of the disk, moved to the half-plane. -/
theorem disk_runs (c : Fin 6 → ℂ) {z : ℝ → ℂ} (hz : ∀ s, ‖z s‖ < 1) {v : ℂ} {t : ℝ} (h : HasDerivAt z v t) :
    ∃ a, Runs (fun s => lifted (hz s)) a t ∧ form u c (lifted (hz t))*a^2 = 4*quadratic u c (z t)*v^2 := by
  have d : HasDerivAt (fun s => upperPoint (z s)) (2*Complex.I/(1-z t)^2*v) t :=
    (upper_deriv (hz t)).comp_of_eq t h rfl
  refine ⟨_,d,?_⟩
  have p := upper_pos (hz t)
  have b := (cay_deriv p).comp_of_eq t d rfl
  have q : 2*Complex.I/(upperPoint (z t)+Complex.I)^2*(2*Complex.I/(1-z t)^2*v) = v :=
    (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (cay_upper (hz s)).symm)).unique h
  change form u c (upperPoint (z t))*_ = _
  rw [form,cay_upper (hz t)]
  linear_combination (4*quadratic u c (z t)*(2*Complex.I/(upperPoint (z t)+Complex.I)^2*(2*Complex.I/(1-z t)^2*v)+v))*q

/-- A bounded reparametrization of the line. -/
def tame (s : ℝ) : ℝ := s/(1+s^2)
theorem tame_in (s : ℝ) : ‖((tame s : ℝ):ℂ)‖ < 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,tame,abs_div,abs_of_pos (by positivity : 0 < 1+s^2),div_lt_one (by positivity),
    ←sq_abs s]
  nlinarith [sq_nonneg (|s|-1),abs_nonneg s]
theorem tame_deriv : HasDerivAt (fun s => ((tame s:ℝ):ℂ)) 1 0 := by
  have h : HasDerivAt tame 1 0 := by
    have := (hasDerivAt_id' (0:ℝ)).div (((hasDerivAt_id' (0:ℝ)).pow 2).const_add 1) (by norm_num)
    simpa [tame] using this
  exact_mod_cast h.ofReal_comp

variable {g : ℝ} (s : ScalarInputs u g)

theorem site_in (q : Faces) (r : ℝ) : ‖DeckFrame.place q.1 ((Hurwitz.centered q.2.val).atZ (tame r))‖ < 1 :=
  DeckFrame.place_in _ ((Hurwitz.centered q.2.val).maps (tame_in r))

/-- A short path through a chamber point. -/
def chamberPath (q : Faces) (r : ℝ) : ℍ := lifted (site_in q r)

/-- The values of the differentials on the chamber path are the chamber fields. -/
theorem chamber_value (q : Faces) (x : SixVector) : ∃ a, Runs (chamberPath q) a 0 ∧ a ≠ 0 ∧
    form u (mixed s x) (chamberPath q 0)*a^2 = 4*bel (item q.1).sign ((theSeed s).field (parts x) q) := by
  let F := (s.analysis.realized u).tiling.chambers.layout.frame q
  have fe (r : ℝ) : F.atZ (tame r) = DeckFrame.place q.1 ((Hurwitz.centered q.2.val).atZ (tame r)) := by
    have h := frame_site_at s q (tame_in r)
    rw [←h]; congr 1
    cases (item q.1).sign <;> simp [direct_value]
  have t0 : ((tame 0 : ℝ):ℂ) = 0 := by simp [tame]
  have fd : HasDerivAt F.atZ (speed s q) 0 := F.center_deriv.differentiableAt.hasDerivAt
  have d : HasDerivAt (fun r : ℝ => DeckFrame.place q.1 ((Hurwitz.centered q.2.val).atZ (tame r))) (speed s q) 0 := by
    have k := fd.comp_of_eq (0:ℝ) tame_deriv t0.symm
    rw [mul_one] at k
    exact k.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => (fe r).symm)
  obtain ⟨a,ha,e⟩ := disk_runs (u := u) (mixed s x) (site_in q) d
  have n : speed s q ≠ 0 := by
    obtain ⟨b,hb,hd⟩ := F.derivative (z := 0) (by simp)
    rwa [fd.unique hd]
  have z0 : DeckFrame.place q.1 ((Hurwitz.centered q.2.val).atZ (tame 0)) = DeckFrame.place q.1 q.2.val := by
    rw [t0,Motion.zero,show (Hurwitz.centered q.2.val).origin = q.2.val from if_pos q.2.property.1]
  refine ⟨a,ha,?_,?_⟩
  · rintro rfl
    have k := ha.unique ((upper_deriv (site_in q 0)).comp_of_eq (0:ℝ) d rfl)
    have m := upper_den_ne (site_in q 0)
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero 2 m)) n k.symm
  · rw [mixed_disk,←z0]
    refine e.trans ?_
    ring

/-- The motion of a chamber path. -/
theorem chamber_motion (k : Symmetry.G) (q : Faces) (r : ℝ) :
    motion u.data.edge k (coverMap u (chamberPath q r)) = coverMap u (chamberPath (moveFace k q) r) := by
  have h := (Hurwitz.centered q.2.val).maps (tame_in r)
  have p1 := u.data.disk.reads _ (site_in q r)
  have p2 := u.data.disk.reads _ (site_in (moveFace k q) r)
  change motion u.data.edge k (u.p (upperPoint _)) = u.p (upperPoint _)
  refine (congrArg _ p1.symm).trans (Eq.trans ?_ p2)
  refine (motion_disk u.data.edge k (site_in q r)).trans ?_
  apply ((fibers u.data.edge (site_in (moveFace k q) r) (act_inside _ _ (site_in q r))).mpr ?_).symm
  have e : (item k).times (item q.1) = item ((relative k).symm q.1) := by
    obtain ⟨j,hj⟩ := labelled_element (times_mem _ _ (named k) (named q.1))
    have s := solve hj.symm
    rw [←hj]
    exact congrArg item ((Equiv.eq_symm_apply _).mpr s)
  exact DeckFrame.lifts_product k q.1 _ e _ (Hurwitz.shift.maps h)

theorem moved_sign (k : Symmetry.G) (q : Faces) :
    (item (moveFace k q).1).sign = if (item k).sign then (item q.1).sign else !(item q.1).sign := by
  have e : (item k).times (item q.1) = item ((relative k).symm q.1) := by
    obtain ⟨j,hj⟩ := labelled_element (times_mem _ _ (named k) (named q.1))
    have s := solve hj.symm
    rw [←hj]
    exact congrArg item ((Equiv.eq_symm_apply _).mpr s)
  change (item ((relative k).symm q.1)).sign = _
  rw [←e]; exact times_sign k q.1

theorem field_motion (k : Symmetry.G) (q : Faces) (x : SixVector) :
    (theSeed s).field (parts x) q = (theSeed s).field (parts (pull k x)) (moveFace k q) := by
  let d := theSeed s
  have f (v : SixIndex → Faces → ℂ) (R : SixIndex → SixIndex → ℝ) (a : SixIndex → ℝ)
      (h : ∀ i, synth v (R i) (moveFace k q) = v i q) :
      synth v a q = synth v (fun j => ∑ i, a i*R i j) (moveFace k q) := by
    simp only [synth] at h ⊢
    simp only [←h,Finset.smul_sum,Finset.sum_smul,smul_smul]
    exact Finset.sum_comm
  have a := f d.plus ((six true).R k) (parts x).1 fun i =>
    Klein.Stability.Tiles.Triangulation.descent _ (six true) d.basis k i q
  have b := f d.minus ((six false).R k) (parts x).2 fun i =>
    Klein.Stability.Tiles.Triangulation.descent _ (six false) (turnSeed d.basis) k i q
  change synth d.plus _ q+synth d.minus _ q = synth d.plus _ _+synth d.minus _ _
  rw [a,b]
  congr 2
  funext j
  simp [parts,pull]

include ref in
/-- The transformation of the six differentials under a symmetry, on velocities. -/
theorem path_motion (k : Symmetry.G) (x : SixVector) {W V : ℝ → ℍ} {t : ℝ} {a b : ℂ}
    (hW : Runs W a t) (hV : Runs V b t)
    (e : ∀ᶠ r in 𝓝 t, motion u.data.edge k (coverMap u (W r)) = coverMap u (V r)) :
    form u (mixed s (pull k x)) (V t)*b^2 = direct (item k).sign (form u (mixed s x) (W t)*a^2) := by
  let p := DeckFrame.frame k
  have hp : p.Named k := DeckFrame.frame_named k
  have sp : (item k).sign = p.pos := p.sign hp
  let P := plane (DeckFrame.w1.mul (p.mul DeckFrame.w1))
  have act (z : ℍ) : motion u.data.edge k (coverMap u z) = coverMap u (P • flipBy p.pos z) := motion_half u hp z
  obtain ⟨q,hq⟩ := onto u.data.edge (coverMap u (W t))
  obtain ⟨c,hc,nc,vc⟩ := chamber_value s q x
  obtain ⟨c',hc',_,vc'⟩ := chamber_value s (moveFace k q) (pull k x)
  -- the chamber path starts over the given point
  have c0 : coverMap u (chamberPath q 0) = coverMap u (W t) := by
    rw [←hq]
    refine (u.data.disk.reads _ (site_in q 0)).symm.trans ?_
    have t0 : ((tame 0 : ℝ):ℂ) = 0 := by simp [tame]
    rw [t0,Motion.zero,show (Hurwitz.centered q.2.val).origin = q.2.val from if_pos q.2.property.1]
    rfl
  obtain ⟨m,hm,km⟩ := (u.exact_periods (chamberPath q 0).im_pos (W t).im_pos).mp c0
  have hm0 := hm
  rw [KSV.same] at hm
  let γ : SL(2,ℝ) := ⟨m,hm.1⟩
  have gz : γ • chamberPath q 0 = W t := UpperHalfPlane.ext ((act_frac γ _).trans km)
  have ga (z : ℍ) : coverMap u (γ • z) = coverMap u z := by
    change u.p ((γ • z : ℍ):ℂ) = u.p z
    rw [act_frac]
    exact u.periods m hm0 _ z.im_pos
  have hA := hc.act γ
  set A : ℝ → ℍ := fun r => γ • chamberPath q r
  set α := rate γ (chamberPath q 0)*c
  have nα : α ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero 2 (frac_den γ (chamberPath q 0).im_pos))) nc
  have A0 : A 0 = W t := gz
  have vA : form u (mixed s x) (W t)*α^2 = 4*bel (item q.1).sign ((theSeed s).field (parts x) q) := by
    rw [←vc,←A0]
    exact path_form ref _ hA hc (Filter.Eventually.of_forall fun r => ga _)
  have hB := (hA.flip p.pos).act P
  have vB : form u (mixed s (pull k x)) ((P • flipBy p.pos (W t) : ℍ):ℂ)*(rate P (flipBy p.pos (W t))*turned p.pos α)^2 =
      4*bel (item (moveFace k q).1).sign ((theSeed s).field (parts x) q) := by
    rw [field_motion s k q x,←vc']
    have h := path_form ref (mixed s (pull k x)) hB hc' (Filter.Eventually.of_forall fun r => by
      exact (act _).symm.trans ((congrArg _ (ga _)).trans (chamber_motion k q r)))
    simpa only [A0] using h
  have vV := path_form ref (mixed s (pull k x)) hV ((hW.flip p.pos).act P)
    (e.mono fun r h => by rw [←h,act])
  rw [vV]
  rw [moved_sign,sp] at vB
  rw [sp]
  revert vB
  cases p.pos
  · intro vB
    simp only [turned,direct_value,flipBy,Bool.false_eq_true,if_false] at vB ⊢
    have h : form u (mixed s (pull k x)) ((P • mirror (W t) : ℍ):ℂ)*(rate P (mirror (W t)) * -conj α)^2 =
        conj (form u (mixed s x) (W t)*α^2) := by
      rw [vA,vB]
      have four : (starRingEnd ℂ) 4 = 4 := Complex.conj_ofNat 4
      cases (item q.1).sign <;> simp [bel,direct_value,four]
    have n : (conj α)^2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero _).mpr nα)
    have k2 : form u (mixed s (pull k x)) ((P • mirror (W t) : ℍ):ℂ)*(rate P (mirror (W t)))^2 =
        conj (form u (mixed s x) (W t)) := by
      apply mul_right_cancel₀ n
      simp only [map_mul,map_pow] at h
      linear_combination h
    simp only [map_mul,map_pow]
    linear_combination (conj a)^2*k2
  · intro vB
    simp only [turned,direct_value,flipBy,if_true] at vB ⊢
    rw [←vA] at vB
    have n : α^2 ≠ 0 := pow_ne_zero 2 nα
    have k2 : form u (mixed s (pull k x)) ((P • W t : ℍ):ℂ)*(rate P (W t))^2 = form u (mixed s x) (W t) := by
      apply mul_right_cancel₀ n
      linear_combination vB
    linear_combination a^2*k2

/-! ### The frames along the curves -/

theorem axis_runs (t : ℝ) : Runs (fun r => point r 0) (point t 0) t := by
  have h : HasDerivAt (fun r : ℝ => Complex.I*Complex.exp (r:ℂ)) (Complex.I*Complex.exp (t:ℂ)) t := by
    simpa using ((Complex.hasDerivAt_exp (t:ℂ)).comp_ofReal).const_mul Complex.I
  have e (r : ℝ) : (point r 0 : ℂ) = Complex.I*Complex.exp (r:ℂ) := by
    rw [point_axis,Complex.ofReal_exp]
  rw [Runs]
  simp only [e]
  exact h

/-- The frame of a covering, from the six differentials. -/
def coverFrame (B : SL(2,ℝ)) (h : vertical L ∈ deck B) :
    Frame (axisLift u ref B h) (surfaceRow s ref) where
  ψ j := pulled u B (coef s j)
  hol j := pulled_hol u B _
  weight j z hz := by
    have k := pulled_deck u B (coef s j) h ⟨z,hz⟩
    obtain ⟨v00,v01,v10,v11⟩ := vertical_entries L
    have p : (Real.exp L : ℂ)*(exp (-L/2):ℝ)*(exp (-L/2):ℝ) = 1 := by
      rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add,show L+ -L/2+ -L/2 = 0 by ring,
        Real.exp_zero,Complex.ofReal_one]
    have p1 : (Real.exp L : ℂ)*(exp (-L/2):ℝ) = (exp (L/2):ℝ) := by
      rw [←Complex.ofReal_mul,←Real.exp_add]; congr 2; ring
    have n' : ((exp (-L/2):ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have e : realFrac (vertical L).val z = (Real.exp L : ℂ)*z := by
      rw [realFrac,v00,v01,v10,v11,←p1,Complex.ofReal_zero,zero_mul,zero_add,add_zero,div_eq_iff n']
      ring
    have r : 1/((((vertical L).val 1 0 : ℝ):ℂ)*z+((vertical L).val 1 1 : ℝ))^2 = (Real.exp L : ℂ) := by
      rw [v10,v11,Complex.ofReal_zero,zero_mul,zero_add,div_eq_iff (pow_ne_zero 2 n')]
      linear_combination -p
    change pulled u B (coef s j) (realFrac (vertical L).val z)*
      (1/((((vertical L).val 1 0 : ℝ):ℂ)*z+((vertical L).val 1 1 : ℝ))^2)^2 = _ at k
    rwa [e,r] at k
  energy z x := by
    have e : ∑ j, pulled u B (coef s j) z*x j = pulled u B (mixed s x) z := by
      change _ = form u (fun i => ∑ j, x j*coef s j i) _*_
      rw [←form_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [pulled]; ring
    have c : (axisLift u ref B h).proj z = coverMap u (B • z) := rfl
    rw [e,c,row_cover,←pulled_size]
    ring

theorem frame_along (B : SL(2,ℝ)) (h : vertical L ∈ deck B) (t : ℝ) (x : SixVector) :
    (coverFrame ref s B h).along t x =
      form u (mixed s x) ((B • point t 0 : ℍ):ℂ)*(rate B (point t 0)*(point t 0:ℂ))^2 := by
  have e : ∑ j, pulled u B (coef s j) (point t 0)*x j = pulled u B (mixed s x) (point t 0) := by
    change _ = form u (fun i => ∑ j, x j*coef s j i) _*_
    rw [←form_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [pulled]; ring
  rw [Frame.along_form]
  change _*(∑ j, pulled u B (coef s j) (point t 0)*x j) = _
  rw [e,pulled,act_frac,rate]; ring

/-- The traces along the curves transform by the explicit matrices. -/
theorem along_motion (k : Symmetry.G) (x : SixVector) (i j : Fin 21) {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (e : ∀ r, motion u.data.edge k (curve u ref i r) = curve u ref j (σ*r+c)) (t : ℝ) :
    (coverFrame ref s (curveFrame ref j) (curve_deck ref j)).along (σ*t+c) (pull k x) =
      direct (item k).sign ((coverFrame ref s (curveFrame ref i) (curve_deck ref i)).along t x) := by
  rw [frame_along,frame_along]
  have h1 := (axis_runs t).act (curveFrame ref i)
  have h2 : Runs (fun r => curveFrame ref j • point (σ*r+c) 0)
      (rate (curveFrame ref j) (point (σ*t+c) 0)*((σ:ℂ)*(point (σ*t+c) 0 : ℂ))) t := by
    have a : Runs (fun r => point (σ*r+c) 0) ((σ:ℂ)*(point (σ*t+c) 0 : ℂ)) t := by
      have l : HasDerivAt (fun r : ℝ => σ*r+c) σ t := by simpa using ((hasDerivAt_id t).const_mul σ).add_const c
      have k : HasDerivAt (fun r : ℝ => (point r 0 : ℂ)) (point (σ*t+c) 0 : ℂ) (σ*t+c) := axis_runs _
      simpa [Runs,Function.comp_def] using k.scomp t l
    exact a.act _
  have h := path_motion ref s k x h1 h2 (Filter.Eventually.of_forall e)
  have sq : (σ:ℂ)^2 = 1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [←h]
  linear_combination (-(form u (mixed s (pull k x)) ((curveFrame ref j • point (σ*t+c) 0 : ℍ):ℂ)*
    (rate (curveFrame ref j) (point (σ*t+c) 0)*(point (σ*t+c) 0 : ℂ))^2))*sq
end Paths

#print axioms path_motion
#print axioms along_motion
end
end Klein.Core.Cylinder
