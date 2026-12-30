import NUnfold

/-! # Smooth angular averages
The average of a locally Lipschitz function over one period, on both sides of
the geodesic, is approximated by its Steklov means. Their derivatives are
difference quotients, so both weak limits follow by dominated convergence. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal
open Primitive.Lifted
open Spline (regular)
open Spline.Cylinder (Divergence arg)
open Spline.Deck.Patches.Window (band eval ix frac)
open Spline.Deck.Patches.Window.Restrictions
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

theorem near_bound {U : V → ℝ} (h : LocallyLipschitz U) {K : Set V} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∃ ε > 0, ∀ p ∈ K, ∀ q, dist q p < ε → |U q-U p| ≤ C*dist q p := by
  choose c t ht hl using h
  obtain ⟨s,_,hs⟩ := hK.elim_nhds_subcover (fun x => interior (t x)) fun x _ => interior_mem_nhds.mpr (ht x)
  obtain ⟨ε,hε,k⟩ := lebesgue_number_lemma_of_metric (c := fun x : s => interior (t x)) hK (fun _ => isOpen_interior)
    (by rwa [iUnion_subtype])
  refine ⟨∑ x ∈ s, (c x:ℝ),Finset.sum_nonneg fun x _ => (c x).coe_nonneg,ε,hε,fun p hp q hq => ?_⟩
  obtain ⟨x,hx⟩ := k p hp
  have a := (hl x).dist_le_mul q (interior_subset (hx hq)) p (interior_subset (hx (Metric.mem_ball_self hε)))
  rw [Real.dist_eq] at a
  exact a.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => (c x:ℝ)) (fun x _ => (c x).coe_nonneg) x.2) dist_nonneg)

variable {U : V → ℝ} {L : ℝ}

/-- The average over one period on both sides. -/
def mean (U : V → ℝ) (L : ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..L, (U (x,t)+U (-x,t))

theorem mean_cont (hU : LocallyLipschitz U) : Continuous (mean U L) := by
  have c := hU.continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_le (n : ℕ) : step n ≤ 1 := by
  unfold step; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The Steklov means of a continuous function. -/
def steklov (W : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := (step n)⁻¹*∫ y in x..x+step n, W y

theorem steklov_deriv {W : ℝ → ℝ} (hW : Continuous W) (n : ℕ) (x : ℝ) :
    HasDerivAt (steklov W n) ((step n)⁻¹*(W (x+step n)-W x)) x := by
  have e : (fun x => ∫ y in x..x+step n, W y) = fun x => (∫ y in (0:ℝ)..x+step n, W y)-∫ y in (0:ℝ)..x, W y := by
    funext z
    exact (intervalIntegral.integral_interval_sub_left (hW.intervalIntegrable _ _) (hW.intervalIntegrable _ _)).symm
  have p (z : ℝ) : HasDerivAt (fun x => ∫ y in (0:ℝ)..x, W y) (W z) z := hW.integral_hasStrictDerivAt 0 z |>.hasDerivAt
  have q := ((p (x+step n)).comp x ((hasDerivAt_id x).add_const (step n))).sub (p x)
  have r := q.const_mul (step n)⁻¹
  convert r using 1
  · funext z; exact congrArg _ (congrFun e z)
  · rw [mul_one]

theorem steklov_lim {W : ℝ → ℝ} (hW : Continuous W) (x : ℝ) : Tendsto (fun n => steklov W n x) atTop (𝓝 (W x)) := by
  have d := (hW.integral_hasStrictDerivAt x x).hasDerivAt
  have s := d.tendsto_slope_zero
  have k : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨step_lim,.of_forall fun n => (step_pos n).ne'⟩
  refine (s.comp k).congr fun n => ?_
  simp [steklov]

theorem steklov_bound {W : ℝ → ℝ} (hW : Continuous W) : ∃ C, ∀ n, ∀ x ∈ Icc (0:ℝ) 2.5, |steklov W n x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hW.continuousOn (s := Icc (0:ℝ) 3.5)
  refine ⟨C,fun n x hx => ?_⟩
  have s := step_pos n
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x+step n) (f := W) (C := C) (fun y hy => by
    rw [uIoc_of_le (by linarith)] at hy
    exact hC y ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2,step_le n]⟩)
  rw [add_sub_cancel_left,abs_of_pos s] at b
  rw [steklov,abs_mul,abs_of_pos (inv_pos.mpr s)]
  calc _ ≤ (step n)⁻¹*(C*step n) := mul_le_mul_of_nonneg_left b (inv_pos.mpr s).le
    _ = C := by field_simp

/-! ### The panels -/

theorem interior_value (b : Spline.Field) {n : ℕ} (hn : n < 15) {y : ℝ} (h0 : (n:ℝ) < 6*y) (h1 : 6*y < n+1) :
    eval b y = b n (6*y-n) := by
  have p : 0 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have e : ⌊6*y⌋₊ = n := (Nat.floor_eq_iff (by positivity)).mpr ⟨h0.le,h1⟩
  simp [eval,frac,ix,e,abs_of_nonneg p,min_eq_left (show n ≤ 14 by omega)]

/-- Sums over panels in the distance variable are integrals of the piecewise function. -/
theorem panels {b : Spline.Field} (hb : regular b) {Q : ℝ → ℝ} (hQ : Continuous Q) :
    ∑ k ∈ Finset.range 15, (∫ r in knot k..knot (k+1), Q (Real.sinh r)*(Real.cosh r*b k (arg k r))) =
      ∫ x in (0:ℝ)..2.5, Q x*eval b x := by
  have one (k : ℕ) (hk : k ∈ Finset.range 15) : (∫ r in knot k..knot (k+1), Q (Real.sinh r)*(Real.cosh r*b k (arg k r))) =
      ∫ x in ((k:ℝ)/6)..(((k+1:ℕ):ℝ)/6), Q x*b k (6*x-k) := by
    have c : Continuous fun x => Q x*b k (6*x-k) := hQ.mul ((hb k hk).comp (by fun_prop))
    have := intervalIntegral.integral_comp_mul_deriv (a := knot k) (b := knot (k+1)) (f := Real.sinh) (f' := Real.cosh)
      (g := fun x => Q x*b k (6*x-k)) (fun x _ => Real.hasDerivAt_sinh x) Real.continuous_cosh.continuousOn c
    rw [knot,knot,Real.sinh_arsinh,Real.sinh_arsinh] at this
    rw [←this]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Function.comp_apply,arg]; ring
  have two (k : ℕ) (hk : k ∈ Finset.range 15) : EqOn (fun x => Q x*b k (6*x-k)) (fun x => Q x*eval b x)
      (Ioo ((k:ℝ)/6) (((k+1:ℕ):ℝ)/6)) := by
    intro x hx
    have h1 := hx.1; have h2 := hx.2
    push_cast at h2
    change _ = Q x*eval b x
    rw [interior_value b (Finset.mem_range.mp hk) (by linarith) (by linarith)]
  have le (k : ℕ) : (k:ℝ)/6 ≤ ((k+1:ℕ):ℝ)/6 := by push_cast; linarith
  have ae (k : ℕ) (hk : k ∈ Finset.range 15) : (fun x => Q x*b k (6*x-k)) =ᵐ[volume.restrict (uIoc ((k:ℝ)/6) (((k+1:ℕ):ℝ)/6))]
      fun x => Q x*eval b x := by
    rw [uIoc_of_le (le k),←restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall (two k hk))
  rw [Finset.sum_congr rfl fun k hk => (one k hk).trans (intervalIntegral.integral_congr_ae_restrict (ae k hk))]
  have t := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => Q x*eval b x) (μ := volume)
    (a := fun k : ℕ => (k:ℝ)/6) (n := 15) (fun k hk => by
      have c : Continuous fun x => Q x*b k (6*x-k) := hQ.mul ((hb k (Finset.mem_range.mpr hk)).comp (by fun_prop))
      exact (c.intervalIntegrable _ _).congr (ae k (Finset.mem_range.mpr hk)))
  refine t.trans ?_
  norm_num

/-- The approximating function of the distance. -/
def approx (U : V → ℝ) (L : ℝ) (n : ℕ) (r : ℝ) : ℝ := steklov (mean U L) n (Real.sinh r)

theorem approx_deriv (hU : LocallyLipschitz U) (n : ℕ) (r : ℝ) : HasDerivAt (approx U L n)
    ((step n)⁻¹*(mean U L (Real.sinh r+step n)-mean U L (Real.sinh r))*Real.cosh r) r :=
  (steklov_deriv (mean_cont hU) n (Real.sinh r)).comp r (Real.hasDerivAt_sinh r)

theorem approx_smooth (hU : LocallyLipschitz U) (n : ℕ) : smoothTest (approx U L n) := by
  refine ⟨fun r => (approx_deriv hU n r).differentiableAt,?_⟩
  rw [show deriv (approx U L n) = _ from funext fun r => (approx_deriv hU n r).deriv]
  have c := mean_cont (L := L) hU
  exact (continuous_const.mul ((c.comp (Real.continuous_sinh.add continuous_const)).sub (c.comp Real.continuous_sinh))).mul Real.continuous_cosh

theorem eval_interval {b : Spline.Field} (hb : regular b) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 2.5, |eval b x| ≤ C := by
  obtain ⟨C,h0,hC⟩ := eval_bound hb
  exact ⟨C,h0,fun x hx => hC x ⟨by linarith [hx.1],hx.2⟩⟩

theorem source_limit (hU : LocallyLipschitz U) {b : Spline.Field} (hb : regular b) :
    Tendsto (fun n => ∑ k ∈ Finset.range 15, sourceTerm (approx U L n) b k) atTop
      (𝓝 (∫ x in (0:ℝ)..2.5, mean U L x*eval b x)) := by
  have c := mean_cont (L := L) hU
  have e (n : ℕ) : ∑ k ∈ Finset.range 15, sourceTerm (approx U L n) b k = ∫ x in (0:ℝ)..2.5, steklov (mean U L) n x*eval b x :=
    panels hb (continuous_iff_continuousAt.mpr fun x => (steklov_deriv c n x).continuousAt)
  simp only [e]
  obtain ⟨M,hM⟩ := steklov_bound c
  obtain ⟨C,_,hC⟩ := eval_interval hb
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M*C) ?_ ?_ (by simp) ?_
  · refine .of_forall fun n => ?_
    have s : Continuous (steklov (mean U L) n) := continuous_iff_continuousAt.mpr fun x => (steklov_deriv c n x).continuousAt
    exact (s.measurable.mul (eval_measurable hb)).aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (0:ℝ) 2.5 := ⟨hx.1.le,hx.2⟩
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hM n x hx') (hC x hx') (abs_nonneg _) ((abs_nonneg _).trans (hM n x hx'))
  · exact .of_forall fun x _ => (steklov_lim c x).mul_const _

/-- The normal derivative averaged over a period. -/
def flow (U : V → ℝ) (L : ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..L, fderiv ℝ U (x,t) (1,0)

theorem quotient_limit (hU : LocallyLipschitz U) (hL : 0 ≤ L) : ∃ C, 0 ≤ C ∧
    (∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 2.5, |(step n)⁻¹*(mean U L (x+step n)-mean U L x)| ≤ C) ∧
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc (0:ℝ) 2.5 →
      Tendsto (fun n => (step n)⁻¹*(mean U L (x+step n)-mean U L x)) atTop (𝓝 (flow U L x-flow U L (-x))) := by
  have K : IsCompact ((Icc (-2.5:ℝ) 2.5) ×ˢ Icc (0:ℝ) L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC,ε,hε,b⟩ := near_bound hU K
  have cU := hU.continuous
  let Q (n : ℕ) (x t : ℝ) : ℝ := (step n)⁻¹*(U (x+step n,t)-U (x,t))
  let R (n : ℕ) (x t : ℝ) : ℝ := (step n)⁻¹*(U (-(x+step n),t)-U (-x,t))
  have split (n : ℕ) (x : ℝ) : (step n)⁻¹*(mean U L (x+step n)-mean U L x) = ∫ t in (0:ℝ)..L, (Q n x t+R n x t) := by
    unfold mean
    rw [←intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Q,R]; ring
  have small : ∀ᶠ n in atTop, step n < ε := step_lim.eventually_lt_const hε
  have bound (n : ℕ) (hn : step n < ε) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 2.5) (t : ℝ) (ht : t ∈ Icc 0 L) :
      |Q n x t+R n x t| ≤ 2*C := by
    have s := step_pos n
    have one (z w : ℝ) (hz : z ∈ Icc (-2.5:ℝ) 2.5) (hw : |w-z| = step n) : |(step n)⁻¹*(U (w,t)-U (z,t))| ≤ C := by
      have d : dist ((w,t):V) (z,t) = step n := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,hw,max_eq_left s.le]
      have := b (z,t) ⟨hz,ht⟩ (w,t) (by rw [d]; exact hn)
      rw [d] at this
      rw [abs_mul,abs_of_pos (inv_pos.mpr s)]
      calc _ ≤ (step n)⁻¹*(C*step n) := mul_le_mul_of_nonneg_left this (inv_pos.mpr s).le
        _ = C := by field_simp
    have p := one x (x+step n) ⟨by linarith [hx.1],hx.2⟩ (by rw [add_sub_cancel_left,abs_of_pos s])
    have q := one (-x) (-(x+step n)) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by
      rw [show -(x+step n)- -x = -step n by ring,abs_neg,abs_of_pos s])
    calc _ ≤ |Q n x t|+|R n x t| := abs_add _ _
      _ ≤ 2*C := by linarith
  refine ⟨2*C*L,by positivity,?_,?_⟩
  · filter_upwards [small] with n hn x hx
    rw [split]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L) (f := fun t => Q n x t+R n x t) (C := 2*C)
      (fun t ht => by rw [uIoc_of_le hL] at ht; exact bound n hn x hx t ⟨ht.1.le,ht.2⟩)
    rwa [sub_zero,abs_of_nonneg hL] at this
  · have a : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ U (x,t) := by
      have := gradient_ae hU
      rw [Measure.volume_eq_prod ℝ ℝ] at this
      exact Measure.ae_ae_of_ae_prod this
    have a' : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ U (-x,t) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae a
    filter_upwards [a,a'] with x h1 h2 hx
    have mf (y : ℝ) : Measurable fun t => fderiv ℝ U (y,t) (1,0) :=
      (measurable_fderiv_apply_const ℝ U (1,0)).comp (measurable_const.prodMk measurable_id)
    obtain ⟨M,hM⟩ := gradient_bound hU K
    have intF (y : ℝ) (hy : y ∈ Icc (-2.5:ℝ) 2.5) : IntervalIntegrable (fun t => fderiv ℝ U (y,t) (1,0)) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
      refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne (mf y).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => ?_))
      have := (fderiv ℝ U (y,t)).le_opNorm (1,0)
      rw [show ‖((1,0):V)‖ = 1 by simp [Prod.norm_def],mul_one] at this
      exact this.trans (hM _ ⟨hy,ht.1.le,ht.2⟩)
    have target : flow U L x-flow U L (-x) = ∫ t in (0:ℝ)..L, (fderiv ℝ U (x,t) (1,0)-fderiv ℝ U (-x,t) (1,0)) :=
      (intervalIntegral.integral_sub (intF x ⟨by linarith [hx.1],hx.2⟩) (intF (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩)).symm
    rw [target]
    simp only [split]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2*C) ?_ ?_ (by simp) ?_
    · exact .of_forall fun n => (by fun_prop : Continuous fun t => Q n x t+R n x t).aestronglyMeasurable
    · filter_upwards [small] with n hn
      exact .of_forall fun t ht => by rw [uIoc_of_le hL] at ht; exact bound n hn x hx t ⟨ht.1.le,ht.2⟩
    · filter_upwards [h1,h2] with t d1 d2 _
      have k : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨step_lim,.of_forall fun n => (step_pos n).ne'⟩
      have line (z e : ℝ) (d : DifferentiableAt ℝ U (z,t)) :
          HasDerivAt (fun r : ℝ => U (z+r*e,t)) (e*fderiv ℝ U (z,t) (1,0)) 0 := by
        have g : HasDerivAt (fun r : ℝ => ((z+r*e,t):V)) (e,0) 0 := by
          have := ((hasDerivAt_id (0:ℝ)).mul_const e).const_add z
          simp only [one_mul] at this
          exact this.prodMk (hasDerivAt_const (0:ℝ) t)
        have d' : HasFDerivAt U (fderiv ℝ U (z,t)) (z+0*e,t) := by rw [zero_mul,add_zero]; exact d.hasFDerivAt
        have := d'.comp_hasDerivAt 0 g
        convert this using 1
        rw [covector_apply _ (e,0)]; simp
      have p := ((line x 1 d1).tendsto_slope_zero).comp k
      have q := ((line (-x) (-1) d2).tendsto_slope_zero).comp k
      convert p.add q using 1
      · funext n
        simp only [Function.comp_apply,smul_eq_mul,Q,R]
        ring_nf
      · ring_nf

theorem energy_limit (hU : LocallyLipschitz U) (hL : 0 ≤ L) {j : Spline.Field} (hj : regular j) :
    Tendsto (fun n => ∑ k ∈ Finset.range 15, energyTerm (approx U L n) j k) atTop
      (𝓝 (∫ x in (0:ℝ)..2.5, (flow U L x-flow U L (-x))*eval j x)) := by
  have c := mean_cont (L := L) hU
  have cQ (n : ℕ) : Continuous fun x => (step n)⁻¹*(mean U L (x+step n)-mean U L x) :=
    continuous_const.mul ((c.comp (continuous_id.add continuous_const)).sub c)
  have e (n : ℕ) : ∑ k ∈ Finset.range 15, energyTerm (approx U L n) j k =
      ∫ x in (0:ℝ)..2.5, (step n)⁻¹*(mean U L (x+step n)-mean U L x)*eval j x := by
    rw [←panels hj (cQ n)]
    refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun r _ => ?_
    simp only [(approx_deriv hU n r).deriv]; ring
  simp only [e]
  obtain ⟨M,hM0,hM,lim⟩ := quotient_limit hU hL
  obtain ⟨C,_,hC⟩ := eval_interval hj
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M*C) ?_ ?_ (by simp) ?_
  · exact .of_forall fun n => ((cQ n).measurable.mul (eval_measurable hj)).aestronglyMeasurable
  · filter_upwards [hM] with n hn
    refine .of_forall fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (0:ℝ) 2.5 := ⟨hx.1.le,hx.2⟩
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hn x hx') (hC x hx') (abs_nonneg _) hM0
  · filter_upwards [lim] with x hx m
    rw [uIoc_of_le (by norm_num)] at m
    exact (hx ⟨m.1.le,m.2⟩).mul_const _

#print axioms source_limit
#print axioms energy_limit
end
end Klein.Fuchs
