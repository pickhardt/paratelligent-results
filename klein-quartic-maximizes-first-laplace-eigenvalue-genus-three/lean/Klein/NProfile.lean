import NFermi
import NGreen

/-! # The radial profile as a function on the line
The matching conditions between panels and at the two ends say that the profile,
extended by zero, is continuously differentiable. -/
namespace Klein.Fuchs
open Set Topology Filter
open Spline Spline.Cylinder
open Spline.Deck.Patches.Window (band ix frac eval even)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

theorem arg_arsinh (n : ℕ) (x : ℝ) : arg n (Real.arsinh x) = 6*x-n := by rw [arg,Real.sinh_arsinh]
theorem cosh_arsinh' (x : ℝ) : Real.cosh (Real.arsinh x)^2 = 1+x^2 := by
  rw [Real.cosh_sq,Real.sinh_arsinh]; ring

section
variable {f j b : Spline.Field} (v : Divergence f j b)
include v

theorem panel_deriv {n : ℕ} (hn : n ∈ Finset.range 15) (x : ℝ) :
    HasDerivAt (fun x => f n (6*x-n)) (j n (6*x-n)/(1+x^2)) x ∧
    HasDerivAt (fun x => j n (6*x-n)) (b n (6*x-n)) x := by
  have a := Real.hasDerivAt_arsinh x
  obtain ⟨p,q⟩ := v.jet n hn (Real.arsinh x)
  have c := cosh_arsinh' x
  have h := (Real.cosh_pos (Real.arsinh x)).ne'
  have s : √(1+x^2) = Real.cosh (Real.arsinh x) := by rw [←c,Real.sqrt_sq (Real.cosh_pos _).le]
  have e (u : ℝ → ℝ) : (fun x : ℝ => u (6*x-n)) = (u ∘ arg n) ∘ Real.arsinh := by
    funext y; simp only [Function.comp_apply,arg_arsinh]
  rw [arg_arsinh] at p q
  constructor
  · rw [e]; convert p.comp x a using 1
    rw [s,←c]; field_simp
  · rw [e]; convert q.comp x a using 1
    rw [s]; field_simp

/-- On each closed panel the piecewise function is the panel formula. -/
theorem panel_value {n : ℕ} (hn : n ∈ Finset.range 15) {y : ℝ} (h0 : (n:ℝ) ≤ 6*y) (h1 : 6*y ≤ n+1) :
    eval f y = f n (6*y-n) ∧ eval j y = j n (6*y-n) := by
  have p : 0 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have m := Finset.mem_range.mp hn
  rcases h1.lt_or_eq with h|h
  · have e : ⌊6*y⌋₊ = n := by
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h0,h⟩
    simp [eval,frac,ix,e,abs_of_nonneg p,min_eq_left (show n ≤ 14 by omega)]
  · have e : ⌊6*y⌋₊ = n+1 := by
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith,by push_cast; linarith⟩
    by_cases k : n = 14
    · subst k
      simp [eval,frac,ix,e,abs_of_nonneg p]
    · have g := v.join n (Finset.mem_range.mpr (by omega))
      have w : 6*y-n = 1 := by linarith
      have r : 6*y-((n+1:ℕ):ℝ) = 0 := by push_cast; linarith
      simp only [eval,frac,ix,e,abs_of_nonneg p,min_eq_left (show n+1 ≤ 14 by omega),w,r]
      exact ⟨g.1.symm,g.2.symm⟩
end

open Classical in
/-- The profile extended by zero. -/
def wave (f : Spline.Field) (x : ℝ) : ℝ := if x ∈ band then eval f x else 0
open Classical in
/-- Its derivative. -/
def slope (j : Spline.Field) (x : ℝ) : ℝ := (if x ∈ band then (if 0 ≤ x then 1 else -1)*eval j x else 0)/(1+x^2)

theorem wave_even (f : Spline.Field) (x : ℝ) : wave f (-x) = wave f x := by
  have : -x ∈ band ↔ x ∈ band := by
    simp only [band,Set.mem_Icc]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  by_cases k : x ∈ band
  · rw [wave,wave,if_pos k,if_pos (this.mpr k),even]
  · rw [wave,wave,if_neg k,if_neg (fun q => k (this.mp q))]

section
variable {f j b : Spline.Field} (v : Divergence f j b)
include v

theorem slope_zero : slope j 0 = 0 := by
  have := (panel_value v (n := 0) (by simp) (y := 0) (by simp) (by simp)).2
  simp only [slope,le_refl,if_true,this]
  norm_num [v.ends.1]

theorem slope_odd (x : ℝ) : slope j (-x) = -slope j x := by
  have h : -x ∈ band ↔ x ∈ band := by
    simp only [band,Set.mem_Icc]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rcases lt_trichotomy x 0 with n|rfl|n
  · by_cases k : x ∈ band
    · rw [slope,slope,if_pos k,if_pos (h.mpr k),even,neg_sq,if_pos (show 0 ≤ -x by linarith),if_neg (not_le.mpr n)]; ring
    · rw [slope,slope,if_neg k,if_neg (fun q => k (h.mp q))]; simp
  · rw [neg_zero,slope_zero v,neg_zero]
  · by_cases k : x ∈ band
    · rw [slope,slope,if_pos k,if_pos (h.mpr k),even,neg_sq,if_pos n.le,if_neg (show ¬0 ≤ -x by linarith)]; ring
    · rw [slope,slope,if_neg k,if_neg (fun q => k (h.mp q))]; simp

theorem wave_panel {n : ℕ} (hn : n ∈ Finset.range 15) {y : ℝ} (h0 : (n:ℝ) ≤ 6*y) (h1 : 6*y ≤ n+1) :
    wave f y = f n (6*y-n) ∧ slope j y = j n (6*y-n)/(1+y^2) := by
  have p : 0 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have m : (n:ℝ) ≤ 14 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have k : y ∈ band := ⟨by linarith,by linarith⟩
  obtain ⟨e,g⟩ := panel_value v hn h0 h1
  simp only [wave,slope,if_pos k,if_pos p,e,g,one_mul,and_self]

theorem wave_outside {y : ℝ} (h : 2.5 ≤ y) : wave f y = 0 ∧ slope j y = 0 := by
  rcases h.lt_or_eq with h|rfl
  · have k : y ∉ band := fun k => not_lt.mpr k.2 h
    simp [wave,slope,k]
  · have := wave_panel v (n := 14) (by simp) (y := 2.5) (by norm_num) (by norm_num)
    norm_num at this
    have e := v.ends
    norm_num
    rw [this.1,this.2,e.2.1,e.2.2]; simp

/-- Locally on either side the function is given by a differentiable formula. -/
theorem wave_sided {x : ℝ} (hx : 0 ≤ x) (s : Set ℝ) (hs : s = Ici x ∨ (s = Iic x ∧ 0 < x)) :
    HasDerivWithinAt (wave f) (slope j x) s x ∧ ContinuousWithinAt (slope j) s x := by
  have piece {n : ℕ} (hn : n ∈ Finset.range 15) (h0 : (n:ℝ) ≤ 6*x) (h1 : 6*x ≤ n+1)
      (near : ∀ᶠ y in 𝓝[s] x, (n:ℝ) ≤ 6*y ∧ 6*y ≤ n+1) :
      HasDerivWithinAt (wave f) (slope j x) s x ∧ ContinuousWithinAt (slope j) s x := by
    obtain ⟨p,q⟩ := panel_deriv v hn x
    obtain ⟨e,g⟩ := wave_panel v hn h0 h1
    constructor
    · rw [g]
      exact p.hasDerivWithinAt.congr_of_eventuallyEq (near.mono fun y hy => (wave_panel v hn hy.1 hy.2).1) e
    · have c : ContinuousAt (fun y : ℝ => j n (6*y-n)/(1+y^2)) x :=
        q.continuousAt.div (by fun_prop) (by positivity)
      exact c.continuousWithinAt.congr_of_eventuallyEq (near.mono fun y hy => (wave_panel v hn hy.1 hy.2).2) g
  have zero (h : 2.5 ≤ x) (near : ∀ᶠ y in 𝓝[s] x, 2.5 ≤ y) :
      HasDerivWithinAt (wave f) (slope j x) s x ∧ ContinuousWithinAt (slope j) s x := by
    obtain ⟨e,g⟩ := wave_outside v h
    constructor
    · rw [g]
      exact (hasDerivWithinAt_const x s (0:ℝ)).congr_of_eventuallyEq (near.mono fun y hy => (wave_outside v hy).1) e
    · exact (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq (near.mono fun y hy => (wave_outside v hy).2) g
  rcases hs with rfl|⟨rfl,pos⟩
  · by_cases h : 2.5 ≤ x
    · exact zero h (eventually_mem_nhdsWithin.mono fun y hy => h.trans hy)
    · push_neg at h
      have a := Nat.floor_le (show 0 ≤ 6*x by positivity)
      have b := Nat.lt_floor_add_one (6*x)
      have m : ⌊6*x⌋₊ < 15 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
      refine piece (Finset.mem_range.mpr m) a b.le ?_
      have near : ∀ᶠ y : ℝ in 𝓝[Ici x] x, 6*y < (⌊6*x⌋₊:ℝ)+1 :=
        mem_nhdsWithin_of_mem_nhds ((show Continuous fun y : ℝ => 6*y by fun_prop).continuousAt.eventually_lt_const b)
      filter_upwards [near,self_mem_nhdsWithin] with y h1 h2
      exact ⟨a.trans (by linarith [Set.mem_Ici.mp h2]),h1.le⟩
  · by_cases h : 2.5 < x
    · refine zero h.le (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [lt_mem_nhds h] with y hy using le_of_lt hy
    · push_neg at h
      obtain ⟨n,hn⟩ : ∃ n, ⌈6*x⌉₊ = n+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (by positivity)).ne'
      have a := Nat.le_ceil (6*x)
      have b := Nat.ceil_lt_add_one (show 0 ≤ 6*x by positivity)
      have m : ⌈6*x⌉₊ ≤ 15 := Nat.ceil_le.mpr (by push_cast; linarith)
      rw [hn] at a b m
      push_cast at a b
      refine piece (Finset.mem_range.mpr (by omega)) (by linarith) a ?_
      have near : ∀ᶠ y : ℝ in 𝓝[Iic x] x, (n:ℝ) < 6*y :=
        mem_nhdsWithin_of_mem_nhds ((show Continuous fun y : ℝ => 6*y by fun_prop).continuousAt.eventually_const_lt (show (n:ℝ) < 6*x by linarith))
      filter_upwards [near,self_mem_nhdsWithin] with y h1 h2
      exact ⟨h1.le,le_trans (by linarith [Set.mem_Iic.mp h2]) a⟩

theorem wave_smooth (x : ℝ) : HasDerivAt (wave f) (slope j x) x ∧ ContinuousAt (slope j) x := by
  have reflect {y : ℝ} (hy : HasDerivAt (wave f) (slope j (-y)) (-y) ∧ ContinuousAt (slope j) (-y)) :
      HasDerivAt (wave f) (slope j y) y ∧ ContinuousAt (slope j) y := by
    have e : wave f = fun z => wave f (-z) := funext fun z => (wave_even f z).symm
    have g : slope j = fun z => -slope j (-z) := funext fun z => by rw [slope_odd v,neg_neg]
    constructor
    · have := hy.1.comp y (hasDerivAt_neg y)
      rw [e,g]; convert this using 1
      simp
    · rw [g]
      exact (ContinuousAt.comp (g := slope j) (f := fun z => -z) hy.2 continuousAt_neg).neg
  have pos {x : ℝ} (h : 0 < x) : HasDerivAt (wave f) (slope j x) x ∧ ContinuousAt (slope j) x := by
    obtain ⟨a,b⟩ := wave_sided v h.le _ (.inl rfl)
    obtain ⟨c,d⟩ := wave_sided v h.le _ (.inr ⟨rfl,h⟩)
    exact ⟨by have t := a.union c; rwa [union_comm,Iic_union_Ici,hasDerivWithinAt_univ] at t,continuousAt_iff_continuous_left'_right'.mpr
      ⟨d.mono Iio_subset_Iic_self,b.mono Ioi_subset_Ici_self⟩⟩
  rcases lt_trichotomy x 0 with h|rfl|h
  · exact reflect (pos (by linarith))
  · obtain ⟨a,b⟩ := wave_sided v le_rfl _ (.inl rfl)
    have c : HasDerivWithinAt (wave f) (slope j 0) (Iic 0) 0 := by
      have t : HasDerivWithinAt (wave f) (slope j 0) (Ici 0) (-(0:ℝ)) := by rwa [neg_zero]
      have := t.comp (0:ℝ) ((hasDerivAt_neg (0:ℝ)).hasDerivWithinAt (s := Iic 0)) (fun y hy => by
        simpa using hy)
      have e : wave f ∘ Neg.neg = wave f := funext fun z => wave_even f z
      rw [slope_zero v] at this ⊢
      have e' : (wave f ∘ fun y => -y) = wave f := e
      rw [zero_mul] at this
      exact (this.congr_of_eventuallyEq (.of_forall fun z => (wave_even f z).symm) (wave_even f 0).symm)
    have d : ContinuousWithinAt (slope j) (Iic 0) 0 := by
      have t : ContinuousWithinAt (slope j) (Ici 0) (-(0:ℝ)) := by rwa [neg_zero]
      have := (t.comp (continuous_neg.continuousWithinAt (s := Iic 0) (x := 0)) (fun y hy => by simpa using hy)).neg
      exact this.congr (fun z _ => by simp [slope_odd v]) (by simp [slope_zero v])
    exact ⟨by have t := a.union c; rwa [union_comm,Iic_union_Ici,hasDerivWithinAt_univ] at t,continuousAt_iff_continuous_left'_right'.mpr
      ⟨d.mono Iio_subset_Iic_self,b.mono Ioi_subset_Ici_self⟩⟩
  · exact pos h

theorem slope_cont : Continuous (slope j) := continuous_iff_continuousAt.mpr fun x => (wave_smooth v x).2
theorem wave_diff : ContDiff ℝ 1 (wave f) := by
  rw [contDiff_one_iff_deriv]
  have e : deriv (wave f) = slope j := funext fun x => (wave_smooth v x).1.deriv
  exact ⟨fun x => (wave_smooth v x).1.differentiableAt,by rw [e]; exact slope_cont v⟩
end

#print axioms wave_diff
end
end Klein.Fuchs
