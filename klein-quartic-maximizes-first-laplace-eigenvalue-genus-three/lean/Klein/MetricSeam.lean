import MetricTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
## Differentiating the individual terms of a marked trace

Each route exponent is an affine displacement plus at most four log seam
entries. The sign of the neighboring cuff is absorbed in the constant and
the slope of the two log-cosh arguments. A route with no seams covers a
purely affine exponent, such as one of the two terms of a cuff trace.
-/
namespace Klein
open Real Set Finset
set_option maxHeartbeats 1800000
noncomputable section
namespace Seam

/-- Value, slope and second derivative along a coordinate segment. -/
structure Jet where
  f : ℝ → ℝ
  g : ℝ → ℝ
  h : ℝ → ℝ

def Valid (a : Jet) (k : ℝ) := ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt a.f (a.g x) x ∧ HasDerivAt a.g (a.h x) x ∧
    0 ≤ a.h x ∧ a.h x ≤ k

def aff (r u : ℝ) : Jet :=
  ⟨fun x => r + u*x,fun _ => u,fun _ => 0⟩

def plus (a b : Jet) : Jet :=
  ⟨fun x => a.f x + b.f x,fun x => a.g x + b.g x,fun x => a.h x + b.h x⟩

def half (a : Jet) : Jet :=
  ⟨fun x => a.f x / 2,fun x => a.g x / 2,fun x => a.h x / 2⟩

theorem line (r u x : ℝ) : HasDerivAt (fun y => r+u*y) u x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul u).const_add r

theorem aff_valid (r u : ℝ) : Valid (aff r u) 0 := by
  intro x _
  exact ⟨line r u x,hasDerivAt_const x u,le_rfl,le_rfl⟩

theorem Valid.plus {a b : Jet} {k l : ℝ} (p : Valid a k) (q : Valid b l) :
    Valid (Seam.plus a b) (k+l) := by
  intro x hx
  obtain ⟨u,v,w,z⟩ := p x hx
  obtain ⟨i,j,m,n⟩ := q x hx
  exact ⟨u.add i,v.add j,add_nonneg w m,add_le_add z n⟩

theorem Valid.half {a : Jet} {k : ℝ} (p : Valid a k) :
    Valid (Seam.half a) (k/2) := by
  intro x hx
  obtain ⟨u,v,w,z⟩ := p x hx
  exact ⟨u.div_const 2,v.div_const 2,div_nonneg w (by norm_num),
    div_le_div_of_nonneg_right z (by norm_num)⟩

theorem Valid.mono {a : Jet} {k l : ℝ} (p : Valid a k) (q : k ≤ l) : Valid a l := by
  intro x hx
  obtain ⟨u,v,w,z⟩ := p x hx
  exact ⟨u,v,w,z.trans q⟩

def cl (r u : ℝ) : Jet :=
  ⟨fun x => log (cosh (r+u*x)),fun x => sinh (r+u*x)*u / cosh (r+u*x),
   fun x => u^2 / cosh (r+u*x)^2⟩

def sl (r u : ℝ) : Jet :=
  ⟨fun x => -log (sinh (r+u*x)),fun x => -(cosh (r+u*x)*u / sinh (r+u*x)),
   fun x => u^2 / sinh (r+u*x)^2⟩

theorem cl_valid (r u : ℝ) : Valid (cl r u) (u^2) := by
  intro x _
  have p := cosh_pos (r+u*x)
  have d := line r u x
  refine ⟨d.cosh.log p.ne',?_,div_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  · have e := (d.sinh.mul_const u).div d.cosh p.ne'
    have eq : cosh (r+u*x)*u*u*cosh (r+u*x) -
        sinh (r+u*x)*u*(sinh (r+u*x)*u) = u^2 := by
      linarith only [congrArg (fun z : ℝ => z*u^2) (cosh_sq_sub_sinh_sq (r+u*x))]
    change HasDerivAt _ (u^2 / cosh (r+u*x)^2) x
    rw [← eq]
    exact e
  · change u^2 / cosh (r+u*x)^2 ≤ u^2
    rw [div_le_iff₀ (pow_pos p 2),cosh_sq]
    linarith only [mul_nonneg (sq_nonneg u) (sq_nonneg (sinh (r+u*x)))]

theorem sinh_lower {t : ℝ} (ht : 1.93 ≤ t) : 3.2 ≤ sinh t := by
  have e : 6.7 ≤ exp t := by
    apply le_trans _ (exp_le_exp_of_le ht)
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.93) 7)
    norm_num [sum_range_succ,Nat.factorial]
  have d : exp (-t) ≤ 0.3 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith
  rw [sinh_eq]
  linarith

theorem sl_valid (r u : ℝ) (ht : ∀ x ∈ Icc (0:ℝ) 1, 1.93 ≤ r + u*x) :
    Valid (sl r u) (0.1*u^2) := by
  intro x hx
  have h := sinh_lower (ht x hx)
  have p : 0 < sinh (r+u*x) := by linarith
  have d := line r u x
  refine ⟨(d.sinh.log p.ne').neg,?_,div_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  · have e := ((d.cosh.mul_const u).div d.sinh p.ne').neg
    have eq : -(sinh (r+u*x)*u*u*sinh (r+u*x) -
        cosh (r+u*x)*u*(cosh (r+u*x)*u)) = u^2 := by
      linarith only [congrArg (fun z : ℝ => z*u^2) (cosh_sq_sub_sinh_sq (r+u*x))]
    change HasDerivAt _ (u^2 / sinh (r+u*x)^2) x
    rw [← eq,neg_div]
    exact e
  · change u^2 / sinh (r+u*x)^2 ≤ 0.1*u^2
    rw [div_le_iff₀ (pow_pos p 2)]
    have lower : 10 ≤ sinh (r+u*x)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left lower (sq_nonneg u)]

/-- The two numerator slopes are (u + v ± w)/2. The sign of v may
already have been reversed. Denominator signs disappear after squaring. -/
structure Entry where
  p : ℝ
  q : ℝ
  r : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  d : ℝ
  hu : |u| ≤ 0.03
  hv : |v| ≤ 0.03
  hw : |w| ≤ 0.03
  hd : d^2 = v^2
  hr : ∀ x ∈ Icc (0:ℝ) 1, 1.93 ≤ r + u*x
  ht : ∀ x ∈ Icc (0:ℝ) 1, 1.93 ≤ t + d*x

def Entry.jet (a : Entry) : Jet :=
  half (plus (plus (cl a.p ((a.u+a.v+a.w)/2)) (cl a.q ((a.u+a.v-a.w)/2)))
    (plus (sl a.r a.u) (sl a.t a.d)))

theorem Entry.bound (a : Entry) : Valid a.jet 0.001215 := by
  apply Valid.mono (Valid.half (Valid.plus
    (Valid.plus (cl_valid _ _) (cl_valid _ _))
    (Valid.plus (sl_valid _ _ a.hr) (sl_valid _ _ a.ht))))
  have sq {b : ℝ} (h : |b| ≤ 0.03) : b^2 ≤ 0.03^2 := by
    obtain ⟨l,r⟩ := abs_le.mp h
    nlinarith
  linarith only [sq a.hu,sq a.hv,sq a.hw,a.hd,sq_nonneg (a.u-a.v)]

def fold : List Entry → Jet
  | [] => aff 0 0
  | x::xs => plus x.jet (fold xs)

theorem fold_valid (l : List Entry) : Valid (fold l) (l.length * (0.001215:ℝ)) := by
  induction l with
  | nil => simpa [fold] using aff_valid 0 0
  | cons x xs ih =>
    rw [fold]
    apply Valid.mono (x.bound.plus ih)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

structure Route where
  a : ℝ
  b : ℝ
  seams : List Entry
  count : seams.length ≤ 4

def Route.jet (r : Route) := plus (aff r.a r.b) (fold r.seams)

theorem Route.bound (r : Route) : Valid r.jet 0.005 := by
  apply Valid.mono ((aff_valid _ _).plus (fold_valid _))
  have z : (r.seams.length : ℝ) ≤ 4 := by exact_mod_cast r.count
  linarith
end Seam

/-- A normalized expansion in explicit seam formulas. Only the identity
and tests on initial gradients need to be supplied for each marked route. -/
structure CircuitData (F : ℝ → ℝ) where
  n : ℕ
  nonempty : 0 < n
  c : ℝ
  m : ℝ
  r : ℕ → Seam.Route
  represent : ∀ x ∈ Icc (0:ℝ) 1,
    F x = (c + m*x) + log (∑ i ∈ range n, exp ((r i).jet.f x))
  centered : (∑ i ∈ range n, exp ((r i).jet.f 0) * (r i).jet.g 0) = 0
  upper : ∀ i ∈ range n, (r i).jet.g 0 ≤ 0.22
  variance : (∑ i ∈ range n, exp ((r i).jet.f 0) * ((r i).jet.g 0)^2) ≤
    0.0081 * ∑ i ∈ range n, exp ((r i).jet.f 0)

def CircuitData.trace {F : ℝ → ℝ} (d : CircuitData F) : TraceData F :=
  ⟨d.n,d.nonempty,d.c,d.m,fun i => (d.r i).jet.f,fun i => (d.r i).jet.g,
    fun i => (d.r i).jet.h,d.represent,fun i _ => (d.r i).bound,
    d.centered,d.upper,d.variance⟩

theorem CircuitData.interpolate {F : ℝ → ℝ} (d : CircuitData F)
    {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    (1-s)*F 0 + s*F 1 - 0.017*s*(1-s)/2 ≤ F s :=
  d.trace.interpolate hs hu

#print axioms CircuitData.interpolate
end
end Klein
