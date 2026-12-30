import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # A Poincaré inequality on a triangle
Reflecting the right isosceles triangle across its long side gives a square, on which
the inequality follows from that on an interval. -/
namespace Klein.Triangle
open MeasureTheory Set
noncomputable section

theorem ae_of {f g : ℝ → ℝ} {a b : ℝ} (h : EqOn f g (uIoc a b)) : f =ᶠ[ae (volume.restrict (uIoc a b))] g :=
  (ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun _ hx => h hx)

/-- The Cauchy-Schwarz inequality on an interval. -/
theorem square_mean {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (c : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x)^2 ≤ (b-a)*∫ x in a..b, f x^2 := by
  rcases h.eq_or_lt with rfl|h'
  · simp
  have i : IntervalIntegrable f volume a b := (by rwa [uIcc_of_le h] : ContinuousOn f (uIcc a b)).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => f x^2) volume a b := (by rw [uIcc_of_le h]; exact c.pow 2 : ContinuousOn (fun x => f x^2) (uIcc a b)).intervalIntegrable
  let m := ∫ x in a..b, f x
  have p : 0 ≤ ∫ x in a..b, ((b-a)*f x-m)^2 := intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _
  have e : (∫ x in a..b, ((b-a)*f x-m)^2) = (b-a)^2*(∫ x in a..b, f x^2)-2*(b-a)*m*m+(b-a)*m^2 := by
    rw [show (fun x => ((b-a)*f x-m)^2) = fun x => ((b-a)^2*f x^2-2*(b-a)*m*f x)+m^2 by funext x; ring,
      intervalIntegral.integral_add ((i2.const_mul _).sub (i.const_mul _)) intervalIntegrable_const,intervalIntegral.integral_sub (i2.const_mul _) (i.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  rw [e] at p
  have : 0 ≤ (b-a)*((b-a)*(∫ x in a..b, f x^2)-m^2) := by linarith
  have := nonneg_of_mul_nonneg_right this (sub_pos.mpr h')
  change m^2 ≤ _; linarith

/-- The interval, from the midpoint. -/
theorem midpoint {h e : ℝ → ℝ} (c : ContinuousOn h (Icc 0 1)) (p : ∀ x, 0 ≤ e x) (i : IntervalIntegrable e volume 0 1)
    (s : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → (h b-h a)^2 ≤ (b-a)*∫ x in a..b, e x) :
    (∫ x in (0:ℝ)..1, (h x-h (1/2))^2) ≤ (∫ x in (0:ℝ)..1, e x)/8 := by
  have sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable e volume a b :=
    i.mono_set (by rw [uIcc_of_le hab,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  have ci {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable (fun x => (h x-h (1/2))^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((c.mono (Icc_subset_Icc ha hb)).sub continuousOn_const).pow 2
  have r : (∫ x in (1/2:ℝ)..1, (h x-h (1/2))^2) ≤ ∫ x in (1/2:ℝ)..1, (x-1/2)*∫ y in (1/2:ℝ)..1, e y := by
    refine intervalIntegral.integral_mono_on (by norm_num) (ci (by norm_num) (by norm_num) le_rfl) (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    refine (s _ _ (by norm_num) hx.1 hx.2).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hx.1]))
    rw [←intervalIntegral.integral_add_adjacent_intervals (sub (by norm_num) hx.1 hx.2) (sub (by linarith [hx.1]) hx.2 le_rfl)]
    linarith [intervalIntegral.integral_nonneg (μ:=volume) hx.2 fun y _ => p y]
  have l : (∫ x in (0:ℝ)..1/2, (h x-h (1/2))^2) ≤ ∫ x in (0:ℝ)..1/2, (1/2-x)*∫ y in (0:ℝ)..1/2, e y := by
    refine intervalIntegral.integral_mono_on (by norm_num) (ci le_rfl (by norm_num) (by norm_num)) (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have := s _ _ hx.1 hx.2 (by norm_num)
    rw [←neg_sub (h x),neg_sq] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hx.2]))
    rw [←intervalIntegral.integral_add_adjacent_intervals (sub le_rfl hx.1 (by linarith [hx.2])) (sub hx.1 hx.2 (by norm_num))]
    linarith [intervalIntegral.integral_nonneg (μ:=volume) hx.1 fun y _ => p y]
  rw [←intervalIntegral.integral_add_adjacent_intervals (ci le_rfl (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (ci (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1) le_rfl),
    ←intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (sub (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1) le_rfl)]
  rw [intervalIntegral.integral_mul_const] at r l
  have r' : (∫ x in (1/2:ℝ)..1, (x-1/2)) = 1/8 := by rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const]; simp [integral_id]; norm_num
  have l' : (∫ x in (0:ℝ)..1/2, (1/2-x)) = 1/8 := by rw [intervalIntegral.integral_sub intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop)]; simp [integral_id]; norm_num
  rw [r'] at r; rw [l'] at l; linarith

/-- The mean minimizes the square deviation. -/
theorem mean_best {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 1)) (k : ℝ) :
    (∫ x in (0:ℝ)..1, (f x-k)^2) = (∫ x in (0:ℝ)..1, (f x-∫ y in (0:ℝ)..1, f y)^2)+((∫ y in (0:ℝ)..1, f y)-k)^2 := by
  have i : IntervalIntegrable f volume 0 1 := (by rwa [uIcc_of_le zero_le_one] : ContinuousOn f (uIcc 0 1)).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => f x^2) volume 0 1 := (by rw [uIcc_of_le zero_le_one]; exact c.pow 2 : ContinuousOn (fun x => f x^2) (uIcc 0 1)).intervalIntegrable
  have e (k : ℝ) : (∫ x in (0:ℝ)..1, (f x-k)^2) = (∫ x in (0:ℝ)..1, f x^2)-2*k*(∫ x in (0:ℝ)..1, f x)+k^2 := by
    rw [show (fun x => (f x-k)^2) = fun x => (f x^2-2*k*f x)+k^2 by funext x; ring,
      intervalIntegral.integral_add (i2.sub (i.const_mul _)) intervalIntegrable_const,intervalIntegral.integral_sub i2 (i.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]; simp
  rw [e,e]; ring

def T : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
theorem T_closed : IsClosed T := by
  have : T = {p | 0 ≤ p.2} ∩ {p | p.2 ≤ p.1} ∩ {p | p.1 ≤ 1} := by ext p; simp [T,and_assoc]
  rw [this]
  exact ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))
theorem T_compact : IsCompact T := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).of_isClosed_subset T_closed
  fun _ hp => ⟨⟨hp.1.trans hp.2.1,hp.2.2⟩,hp.1,hp.2.1.trans hp.2.2⟩

theorem slice_meas (g : ℝ → ℝ) {a b : ℝ} (h : a ≤ b) (S : Set ℝ) (hS : S = Icc a b) : (∫ x, S.indicator g x) = ∫ x in a..b, g x := by
  rw [hS,MeasureTheory.integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h]

theorem columns {φ : ℝ × ℝ → ℝ} (c : ContinuousOn φ T) :
    (∫ p in T, φ p) = (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..s, φ (s,t)) ∧ IntervalIntegrable (fun s => ∫ t in (0:ℝ)..s, φ (s,t)) volume 0 1 := by
  have i : Integrable (T.indicator φ) (volume.prod volume) := (integrable_indicator_iff T_closed.measurableSet).mpr (c.integrableOn_compact T_compact)
  have e (s : ℝ) : (∫ t, T.indicator φ (s,t)) = (Icc (0:ℝ) 1).indicator (fun s => ∫ t in (0:ℝ)..s, φ (s,t)) s := by
    by_cases h : s ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem h,←slice_meas _ h.1 (Icc 0 s) rfl]; congr 1; funext t
      by_cases k : t ∈ Icc 0 s
      · rw [indicator_of_mem k,indicator_of_mem (show (s,t) ∈ T from ⟨k.1,k.2,h.2⟩)]
      · rw [indicator_of_not_mem k,indicator_of_not_mem (show (s,t) ∉ T from fun q => k ⟨q.1,q.2.1⟩)]
    · rw [indicator_of_not_mem h]
      refine (MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)).trans (MeasureTheory.integral_zero _ _)
      exact indicator_of_not_mem (fun q : (s,t) ∈ T => h ⟨q.1.trans q.2.1,q.2.2⟩) _
  constructor
  · rw [←MeasureTheory.integral_indicator T_closed.measurableSet,Measure.volume_eq_prod,integral_prod _ i]
    simp only [e]; exact slice_meas _ zero_le_one _ rfl
  · have := i.integral_prod_left
    simp only [e] at this
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (integrable_indicator_iff measurableSet_Icc).mp this

theorem rows {φ : ℝ × ℝ → ℝ} (c : ContinuousOn φ T) :
    (∫ p in T, φ p) = (∫ t in (0:ℝ)..1, ∫ s in t..1, φ (s,t)) ∧ IntervalIntegrable (fun t => ∫ s in t..1, φ (s,t)) volume 0 1 := by
  have i : Integrable (T.indicator φ) (volume.prod volume) := (integrable_indicator_iff T_closed.measurableSet).mpr (c.integrableOn_compact T_compact)
  have e (t : ℝ) : (∫ s, T.indicator φ (s,t)) = (Icc (0:ℝ) 1).indicator (fun t => ∫ s in t..1, φ (s,t)) t := by
    by_cases h : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem h,←slice_meas _ h.2 (Icc t 1) rfl]; congr 1; funext s
      by_cases k : s ∈ Icc t 1
      · rw [indicator_of_mem k,indicator_of_mem (show (s,t) ∈ T from ⟨h.1,k.1,k.2⟩)]
      · rw [indicator_of_not_mem k,indicator_of_not_mem (show (s,t) ∉ T from fun q => k ⟨q.2.1,q.2.2⟩)]
    · rw [indicator_of_not_mem h]
      refine (MeasureTheory.integral_congr_ae (.of_forall fun s => ?_)).trans (MeasureTheory.integral_zero _ _)
      exact indicator_of_not_mem (fun q : (s,t) ∈ T => h ⟨q.1,q.2.1.trans q.2.2⟩) _
  constructor
  · rw [←MeasureTheory.integral_indicator T_closed.measurableSet,Measure.volume_eq_prod,integral_prod_symm _ i]
    simp only [e]; exact slice_meas _ zero_le_one _ rfl
  · have := i.integral_prod_right
    simp only [e] at this
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (integrable_indicator_iff measurableSet_Icc).mp this

variable {v v₁ v₂ : ℝ → ℝ → ℝ}

structure Smooth (v v₁ v₂ : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous fun p : ℝ × ℝ => v p.1 p.2
  first : ContinuousOn (fun p : ℝ × ℝ => v₁ p.1 p.2) T
  second : ContinuousOn (fun p : ℝ × ℝ => v₂ p.1 p.2) T
  d₁ : ∀ s t, (s,t) ∈ T → HasDerivAt (fun s => v s t) (v₁ s t) s
  d₂ : ∀ s t, (s,t) ∈ T → HasDerivAt (fun t => v s t) (v₂ s t) t

theorem Smooth.row (h : Smooth v v₁ v₂) {t a b : ℝ} (ht : 0 ≤ t) (ta : t ≤ a) (ab : a ≤ b) (b1 : b ≤ 1) :
    (v b t-v a t)^2 ≤ (b-a)*∫ s in a..b, v₁ s t^2 := by
  have c : ContinuousOn (fun s => v₁ s t) (Icc a b) :=
    h.first.comp (f:=fun s => (s,t)) (by fun_prop) fun s hs => ⟨ht,ta.trans hs.1,hs.2.trans b1⟩
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => h.d₁ s t (by rw [uIcc_of_le ab] at hs; exact ⟨ht,ta.trans hs.1,hs.2.trans b1⟩))
    (by rwa [uIcc_of_le ab] : ContinuousOn _ (uIcc a b)).intervalIntegrable]
  exact square_mean ab c
theorem Smooth.column (h : Smooth v v₁ v₂) {s a b : ℝ} (hs : s ≤ 1) (a0 : 0 ≤ a) (ab : a ≤ b) (bs : b ≤ s) :
    (v s b-v s a)^2 ≤ (b-a)*∫ t in a..b, v₂ s t^2 := by
  have c : ContinuousOn (fun t => v₂ s t) (Icc a b) :=
    h.second.comp (f:=fun t => (s,t)) (by fun_prop) fun t ht => ⟨a0.trans ht.1,ht.2.trans bs,hs⟩
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h.d₂ s t (by rw [uIcc_of_le ab] at ht; exact ⟨a0.trans ht.1,ht.2.trans bs,hs⟩))
    (by rwa [uIcc_of_le ab] : ContinuousOn _ (uIcc a b)).intervalIntegrable]
  exact square_mean ab c

/-- The reflected function and the square of its slope. -/
def V (v : ℝ → ℝ → ℝ) (s t : ℝ) := v (max s t) (min s t)
def slope (v₁ v₂ : ℝ → ℝ → ℝ) (t s : ℝ) := if s ≤ t then v₂ t s^2 else v₁ s t^2

theorem Smooth.slope_int (h : Smooth v v₁ v₂) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (slope v₁ v₂ t) volume 0 1 ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ t → (∫ s in a..b, slope v₁ v₂ t s) = ∫ s in a..b, v₂ t s^2) ∧
      (∀ a b, t ≤ a → a ≤ b → b ≤ 1 → (∫ s in a..b, slope v₁ v₂ t s) = ∫ s in a..b, v₁ s t^2) := by
  have c2 : ContinuousOn (fun s => v₂ t s^2) (Icc 0 t) := (h.second.comp (f:=fun s => (t,s)) (by fun_prop) fun s hs => ⟨hs.1,hs.2,ht.2⟩).pow 2
  have c1 : ContinuousOn (fun s => v₁ s t^2) (Icc t 1) := (h.first.comp (f:=fun s => (s,t)) (by fun_prop) fun s hs => ⟨ht.1,hs.1,hs.2⟩).pow 2
  have e2 (a b : ℝ) (ab : a ≤ b) (bt : b ≤ t) : EqOn (fun s => v₂ t s^2) (slope v₁ v₂ t) (uIoc a b) := fun s hs => by
    rw [uIoc_of_le ab] at hs; simp only [slope]; rw [if_pos (hs.2.trans bt)]
  have e1 (a b : ℝ) (ab : a ≤ b) (ta : t ≤ a) : EqOn (fun s => v₁ s t^2) (slope v₁ v₂ t) (uIoc a b) := fun s hs => by
    rw [uIoc_of_le ab] at hs; simp only [slope]; rw [if_neg (not_le_of_gt (ta.trans_lt hs.1))]
  refine ⟨?_,fun a b _ ab bt => (intervalIntegral.integral_congr_ae (.of_forall fun s hs => e2 a b ab bt hs)).symm,
    fun a b ta ab _ => (intervalIntegral.integral_congr_ae (.of_forall fun s hs => e1 a b ab ta hs)).symm⟩
  exact ((by rwa [uIcc_of_le ht.1] : ContinuousOn _ (uIcc 0 t)).intervalIntegrable.congr (ae_of (e2 0 t ht.1 le_rfl))).trans
    ((by rwa [uIcc_of_le ht.2] : ContinuousOn _ (uIcc t 1)).intervalIntegrable.congr (ae_of (e1 t 1 ht.2 le_rfl)))

theorem slope_pos (t s : ℝ) : 0 ≤ slope v₁ v₂ t s := by unfold slope; split <;> positivity

theorem Smooth.step (h : Smooth v v₁ v₂) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a b : ℝ) (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1) :
    (V v b t-V v a t)^2 ≤ (b-a)*∫ s in a..b, slope v₁ v₂ t s := by
  obtain ⟨i,i2,i1⟩ := h.slope_int ht
  rcases le_total b t with bt|tb
  · rw [i2 a b a0 ab bt]; simp only [V,max_eq_right bt,min_eq_left bt,max_eq_right (ab.trans bt),min_eq_left (ab.trans bt)]
    exact h.column ht.2 a0 ab bt
  rcases le_total t a with ta|at'
  · rw [i1 a b ta ab b1]; simp only [V,max_eq_left tb,min_eq_right tb,max_eq_left ta,min_eq_right ta]
    exact h.row ht.1 ta ab b1
  have r := h.row ht.1 le_rfl tb b1
  have c := h.column ht.2 a0 at' le_rfl
  have sub {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable (slope v₁ v₂ t) volume x y :=
    i.mono_set (by rw [uIcc_of_le xy,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  rw [←intervalIntegral.integral_add_adjacent_intervals (sub a0 at' ht.2) (sub ht.1 tb b1),i2 a t a0 at' le_rfl,i1 t b le_rfl tb b1]
  simp only [V,max_eq_left tb,min_eq_right tb,max_eq_right at',min_eq_left at']
  have hX := intervalIntegral.integral_nonneg (μ:=volume) at' fun y _ => sq_nonneg (v₂ t y)
  have hY := intervalIntegral.integral_nonneg (μ:=volume) tb fun y _ => sq_nonneg (v₁ y t)
  generalize (∫ y in a..t, v₂ t y^2) = X at *
  generalize (∫ y in t..b, v₁ y t^2) = Y at *
  have hp := sub_nonneg.mpr at'; have hq := sub_nonneg.mpr tb
  rw [show b-a = (t-a)+(b-t) by ring,show v b t-v t a = (v t t-v t a)+(v b t-v t t) by ring]
  generalize t-a = p at *; generalize b-t = q at *
  generalize v t t-v t a = x at *; generalize v b t-v t t = y at *
  have k : 2*(x*y) ≤ p*Y+q*X := by
    have : (x*y)^2 ≤ (p*Y)*(q*X) := by nlinarith [mul_le_mul c r (sq_nonneg y) (mul_nonneg hp hX)]
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    nlinarith [sq_nonneg (p*Y-q*X)]
  nlinarith

theorem V_symm (s t : ℝ) : V v s t = V v t s := by simp only [V,max_comm,min_comm]
theorem Smooth.V_cont (h : Smooth v v₁ v₂) : Continuous fun p : ℝ × ℝ => V v p.1 p.2 :=
  h.cont.comp (f:=fun p : ℝ × ℝ => (max p.1 p.2,min p.1 p.2)) (by fun_prop)

theorem Smooth.unfold (h : Smooth v v₁ v₂) (k : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (V v s t-k)^2) = 2*∫ p in T, (v p.1 p.2-k)^2 := by
  have c : Continuous fun p : ℝ × ℝ => (v p.1 p.2-k)^2 := (h.cont.sub continuous_const).pow 2
  have r := rows c.continuousOn; have l := columns c.continuousOn
  rw [two_mul]; nth_rw 1 [l.1]; rw [r.1,←intervalIntegral.integral_add l.2 r.2]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have cV : Continuous fun s => (V v s t-k)^2 := ((h.V_cont.comp (by fun_prop : Continuous fun s : ℝ => (s,t))).sub continuous_const).pow 2
  simp only
  rw [←intervalIntegral.integral_add_adjacent_intervals (cV.intervalIntegrable 0 t) (cV.intervalIntegrable t 1)]
  congr 1
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs; simp only [V,max_eq_right hs.2,min_eq_left hs.2]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.2] at hs; simp only [V,max_eq_left hs.1,min_eq_right hs.1]

theorem Smooth.energy (h : Smooth v v₁ v₂) :
    (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, slope v₁ v₂ t s) = (∫ p in T, v₁ p.1 p.2^2)+∫ p in T, v₂ p.1 p.2^2 ∧
    IntervalIntegrable (fun t => ∫ s in (0:ℝ)..1, slope v₁ v₂ t s) volume 0 1 := by
  have r := rows (h.first.pow 2); have l := columns (h.second.pow 2)
  have e : EqOn (fun t => ∫ s in (0:ℝ)..1, slope v₁ v₂ t s) (fun t => (∫ s in t..1, v₁ s t^2)+∫ s in (0:ℝ)..t, v₂ t s^2) (uIcc 0 1) := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨i,i2,i1⟩ := h.slope_int ht
    have sub {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable (slope v₁ v₂ t) volume x y :=
      i.mono_set (by rw [uIcc_of_le xy,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
    simp only
    rw [←intervalIntegral.integral_add_adjacent_intervals (sub le_rfl ht.1 ht.2) (sub ht.1 ht.2 le_rfl),i2 0 t le_rfl ht.1 le_rfl,i1 t 1 le_rfl ht.2 le_rfl,add_comm]
  constructor
  · rw [intervalIntegral.integral_congr e]; simp only at r l
    rw [r.1,l.1]; exact intervalIntegral.integral_add r.2 l.2
  · exact (r.2.add l.2).congr (ae_of fun t ht => (e (uIoc_subset_uIcc ht)).symm)

/-- The Poincaré inequality for the triangle. -/
theorem Smooth.poincare (h : Smooth v v₁ v₂) :
    ∃ k, (∫ p in T, (v p.1 p.2-k)^2) ≤ ((∫ p in T, v₁ p.1 p.2^2)+∫ p in T, v₂ p.1 p.2^2)/8 := by
  obtain ⟨en,ei⟩ := h.energy
  have cV := h.V_cont
  have cs (t : ℝ) : Continuous fun s => V v s t := cV.comp (by fun_prop : Continuous fun s : ℝ => (s,t))
  have ct (s : ℝ) : Continuous fun t => V v s t := cV.comp (by fun_prop : Continuous fun t : ℝ => (s,t))
  let m (t : ℝ) := ∫ s in (0:ℝ)..1, V v s t
  have cm : Continuous m := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun t s => V v s t)
    (cV.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2,p.1))) 0 1
  refine ⟨m (1/2),?_⟩
  have mid (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := midpoint (cs t).continuousOn (slope_pos (v₁:=v₁) (v₂:=v₂) t) (h.slope_int ht).1 (h.step ht)
  -- within a row
  have A : (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (V v s t-m t)^2) ≤ ∫ t in (0:ℝ)..1, (∫ s in (0:ℝ)..1, slope v₁ v₂ t s)/8 := by
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable ?_ _ _) (ei.div_const 8) fun t ht => ?_
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun t s => (V v s t-m t)^2)
        (((cV.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2,p.1))).sub (cm.comp continuous_fst)).pow 2) 0 1
    · have := mean_best (cs t).continuousOn (V v (1/2) t)
      have k := mid t ht
      change (∫ s in (0:ℝ)..1, (V v s t-∫ s in (0:ℝ)..1, V v s t)^2) ≤ _
      linarith [sq_nonneg ((∫ s in (0:ℝ)..1, V v s t)-V v (1/2) t)]
  -- between rows
  have cd : Continuous fun p : ℝ × ℝ => (V v p.2 p.1-V v p.2 (1/2))^2 :=
    ((cV.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2,p.1))).sub (cV.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2,(1/2:ℝ))))).pow 2
  have B : (∫ t in (0:ℝ)..1, (m t-m (1/2))^2) ≤ ∫ t in (0:ℝ)..1, (∫ s in (0:ℝ)..1, slope v₁ v₂ t s)/8 := by
    have b1 : (∫ t in (0:ℝ)..1, (m t-m (1/2))^2) ≤ ∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (V v s t-V v s (1/2))^2 := by
      refine intervalIntegral.integral_mono_on zero_le_one (((cm.sub continuous_const).pow 2).intervalIntegrable _ _)
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun t s => (V v s t-V v s (1/2))^2) cd 0 1).intervalIntegrable _ _) fun t _ => ?_
      have := square_mean zero_le_one ((cs t).sub (cs (1/2))).continuousOn
      rw [sub_zero,one_mul,intervalIntegral.integral_sub ((cs t).intervalIntegrable _ _) ((cs _).intervalIntegrable _ _)] at this
      exact this
    refine b1.trans ?_
    have swap : (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (V v s t-V v s (1/2))^2) = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, (V v s t-V v s (1/2))^2 := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      refine integral_integral_swap (f:=fun t s => (V v s t-V v s (1/2))^2) ?_
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      exact (cd.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [swap]
    refine intervalIntegral.integral_mono_on zero_le_one ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun s t => (V v s t-V v s (1/2))^2)
      (cd.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2,p.1))) 0 1).intervalIntegrable _ _) (ei.div_const 8) fun s hs => ?_
    have := mid s hs
    simpa only [V_symm s] using this
  have total : (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (V v s t-m (1/2))^2) =
      (∫ t in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (V v s t-m t)^2)+∫ t in (0:ℝ)..1, (m t-m (1/2))^2 := by
    rw [←intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun t _ => mean_best (cs t).continuousOn _
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun t s => (V v s t-m t)^2)
        (((cV.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2,p.1))).sub (cm.comp continuous_fst)).pow 2) 0 1).intervalIntegrable _ _
    · exact ((cm.sub continuous_const).pow 2).intervalIntegrable _ _
  rw [h.unfold] at total
  rw [intervalIntegral.integral_div,en] at A B
  linarith

/-- The inequality for a function that vanishes on one leg. -/
theorem Smooth.dirichlet (h : Smooth v v₁ v₂) (z : ∀ s, 0 ≤ s → s ≤ 1 → v s 0 = 0) :
    (∫ p in T, v p.1 p.2^2) ≤ (∫ p in T, v₂ p.1 p.2^2)/2 := by
  have l := columns (h.second.pow 2); have k := columns (h.cont.pow 2).continuousOn
  simp only at l k
  rw [l.1,k.1,←intervalIntegral.integral_div]
  refine intervalIntegral.integral_mono_on zero_le_one k.2 (l.2.div_const 2) fun s hs => ?_
  have cv : Continuous fun t => v s t := h.cont.comp (by fun_prop : Continuous fun t : ℝ => (s,t))
  have c2 : ContinuousOn (fun t => v₂ s t^2) (Icc 0 s) := (h.second.comp (f:=fun t => (s,t)) (by fun_prop) fun t ht => ⟨ht.1,ht.2,hs.2⟩).pow 2
  have E := intervalIntegral.integral_nonneg (μ:=volume) hs.1 fun y _ => sq_nonneg (v₂ s y)
  have : (∫ t in (0:ℝ)..s, v s t^2) ≤ ∫ t in (0:ℝ)..s, t*∫ y in (0:ℝ)..s, v₂ s y^2 := by
    refine intervalIntegral.integral_mono_on hs.1 ((cv.pow 2).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have := h.column hs.2 le_rfl ht.1 ht.2
    rw [z s hs.1 hs.2,sub_zero,sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ ht.1)
    have i (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ s) : IntervalIntegrable (fun t => v₂ s t^2) volume a b :=
      (c2.mono (by rw [uIcc_of_le ab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
    rw [←intervalIntegral.integral_add_adjacent_intervals (i 0 t le_rfl ht.1 ht.2) (i t s ht.1 ht.2 le_rfl)]
    linarith [intervalIntegral.integral_nonneg (μ:=volume) ht.2 fun y _ => sq_nonneg (v₂ s y)]
  rw [intervalIntegral.integral_mul_const,integral_id] at this
  refine this.trans ?_
  have : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  nlinarith

#print axioms Smooth.poincare
#print axioms Smooth.dirichlet
end
end Klein.Triangle
