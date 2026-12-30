import GHBoundary

/-! # The torus estimate from marked holonomies

For a marked pair (A,B), changing its orientation or cyclically
relabelling the three curves gives another marked pair. The Fricke
equation and the effect of a flip on the half-traces are consequences
of determinant one, proved below by explicit entry calculations.
-/
namespace Klein.Short
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

structure Lift where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a*d - b*c = 1

namespace Lift
variable (A B : Lift)

def inv : Lift := ⟨A.d,-A.b,-A.c,A.a,by linear_combination A.det⟩
def mul : Lift :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d,
    by linear_combination (B.a*B.d-B.b*B.c) * A.det + B.det⟩
def half := (A.a + A.d)/2
def boundary := ((A.mul B).mul A.inv).mul B.inv

theorem flip : (A.mul B.inv).half = 2*A.half*B.half - (A.mul B).half := by
  simp only [half,mul,inv]
  ring

theorem rotate : (B.mul (A.mul B).inv).half = A.half := by
  simp only [half,mul,inv]
  linear_combination ((A.a + A.d)/2) * B.det

theorem swap : (B.mul A).half = (A.mul B).half := by
  simp only [half,mul]
  ring

theorem fricke : -(A.boundary B).half =
    1 + 4*A.half*B.half*(A.mul B).half - 2*(A.half^2+B.half^2+(A.mul B).half^2) := by
  simp only [boundary,half,mul,inv]
  linear_combination (B.a*B.d-B.b*B.c-(B.a+B.d)^2/2) * A.det +
    (1-(A.a+A.d)^2/2) * B.det

end Lift

/-- Positive lifts of ordered, oriented pairs of slopes crossing once.
The set of half-traces of simple slopes has finite bounded sublevels. -/
structure Markings (S h : ℝ) where
  slopes : Set ℝ
  finite : ∀ b, {x ∈ slopes | x ≤ b}.Finite
  sys : ∀ x ∈ slopes, cosh (S/2) ≤ x
  marked : Lift → Lift → Prop
  start : ∃ A B, marked A B
  simple : ∀ A B, marked A B → A.half ∈ slopes
  cuff : ∀ A B, marked A B → -(A.boundary B).half = cosh (h/2)
  swap : ∀ A B, marked A B → marked B A
  rotate : ∀ A B, marked A B → marked B (A.mul B).inv
  reverse : ∀ A B, marked A B → marked A B.inv

namespace Markings
variable {S h : ℝ} (m : Markings S h) {x y z : ℝ}

def Realizes (x y z : ℝ) : Prop :=
  ∃ A B, m.marked A B ∧ A.half = x ∧ B.half = y ∧ (A.mul B).half = z

variable {m} (a : m.Realizes x y z)

include a in
theorem Realizes.turn : m.Realizes y z x := by
  obtain ⟨A,B,p,rfl,rfl,rfl⟩ := a
  exact ⟨B,(A.mul B).inv,m.rotate _ _ p,rfl,by simp [Lift.half,Lift.inv,add_comm],A.rotate B⟩

include a in
theorem Realizes.exchange : m.Realizes y x z := by
  obtain ⟨A,B,p,rfl,rfl,rfl⟩ := a
  exact ⟨B,A,m.swap _ _ p,rfl,rfl,A.swap B⟩

include a in
theorem Realizes.other : m.Realizes x y (2*x*y-z) := by
  obtain ⟨A,B,p,rfl,rfl,rfl⟩ := a
  exact ⟨A,B.inv,m.reverse _ _ p,rfl,by simp [Lift.half,Lift.inv,add_comm],A.flip B⟩

include a in
theorem Realizes.mem : x ∈ m.slopes := by
  obtain ⟨A,B,p,rfl,_,_⟩ := a
  exact m.simple _ _ p

include a in
theorem Realizes.equation : cosh (h/2) = 1 + 4*x*y*z - 2*(x^2 + y^2 + z^2) := by
  obtain ⟨A,B,p,rfl,rfl,rfl⟩ := a
  exact (m.cuff _ _ p).symm.trans (A.fricke B)


def sorted (m : Markings S h) : Set (ℝ × ℝ × ℝ) :=
  {t | m.Realizes t.1 t.2.1 t.2.2 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}

include a in
theorem Realizes.sort : ∃ t ∈ m.sorted, height t = x + y + z := by
  rcases le_total x y with p|p
  · rcases le_total y z with q|q
    · exact ⟨(x,y,z),⟨a,p,q⟩,rfl⟩
    rcases le_total x z with r|r
    · exact ⟨(x,z,y),⟨a.exchange.turn,r,q⟩,by simp only [height]; ring⟩
    · exact ⟨(z,x,y),⟨a.turn.turn,r,p⟩,by simp only [height]; ring⟩
  · rcases le_total x z with q|q
    · exact ⟨(y,x,z),⟨a.exchange,p,q⟩,by simp only [height]; ring⟩
    rcases le_total y z with r|r
    · exact ⟨(y,z,x),⟨a.turn,r,q⟩,by simp only [height]; ring⟩
    · exact ⟨(z,y,x),⟨a.turn.exchange,r,p⟩,by simp only [height]; ring⟩

variable (m)

theorem bounded (b : ℝ) : {t ∈ m.sorted | height t ≤ b}.Finite := by
  have f := m.finite b
  apply (f.prod (f.prod f)).subset
  rintro ⟨x,y,z⟩ ⟨⟨u,h1,h2⟩,hb⟩
  change m.Realizes x y z at u
  change x ≤ y at h1
  change y ≤ z at h2
  change x + y + z ≤ b at hb
  have lb : 1 ≤ x := (one_le_cosh _).trans (m.sys x u.mem)
  exact ⟨⟨u.mem,by linarith⟩,⟨u.turn.mem,by linarith⟩,⟨u.turn.turn.mem,by linarith⟩⟩

def fricke : Fricke S h where
  triples := m.sorted
  exists_triangle := by
    obtain ⟨A,B,p⟩ := m.start
    have a : m.Realizes A.half B.half (A.mul B).half := ⟨A,B,p,rfl,rfl,rfl⟩
    obtain ⟨t,mem,_⟩ := a.sort
    exact ⟨t,mem⟩
  finite := m.bounded
  ordered x _ _ h' := ⟨m.sys x h'.1.mem,h'.2⟩
  equation _ _ _ h' := h'.1.equation
  flip _ _ _ h' := h'.1.other.sort

include m in
theorem bound : cosh (S/2) - 1/2 ≤ cosh (h/6) := m.fricke.bound

end Markings

def Sides.ofMarkings {S h : ℝ} (left right : ℕ)
    (euler : (2 * left - 1) + (2 * right - 1) = 4)
    (a : left = 1 → Nonempty (Markings S h))
    (b : right = 1 → Nonempty (Markings S h)) : Sides S h where
  left := left
  right := right
  euler := euler
  first p := (a p).map Markings.fricke
  second p := (b p).map Markings.fricke

#print axioms Markings.bound
#print axioms Sides.ofMarkings

/-- Put the first axis on the vertical geodesic. Opposite signs of
the endpoints of the other axis give Y.b * Y.c > 0. Only the trace of
the commutator has to be preserved by this change of chart. -/
def Lift.crosses (A B : Lift) : Prop :=
  ∃ X Y : Lift, X.b = 0 ∧ X.c = 0 ∧ X.a ≠ X.d ∧ 0 < Y.b*Y.c ∧
    (A.boundary B).half = (X.boundary Y).half

theorem Lift.cuff_of_crossing (A B : Lift) (h : ℝ) (cross : A.crosses B)
    (len : |(A.boundary B).half| = cosh (h/2)) :
    -(A.boundary B).half = cosh (h/2) := by
  obtain ⟨X,Y,b,c,ne,s,e⟩ := cross
  have k : X.a * X.d = 1 := by simpa [b,c] using X.det
  have id : (X.boundary Y).half = 1 - (X.a-X.d)^2 * (Y.b*Y.c) / 2 := by
    simp only [Lift.boundary,Lift.half,Lift.mul,Lift.inv,b,c]
    linear_combination (Y.a*Y.d-Y.b*Y.c) * k + Y.det
  have p := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) s
  have neg : (A.boundary B).half < 0 := by
    by_contra! q
    rw [abs_of_nonneg q] at len
    linarith only [e,id,len,p,one_le_cosh (h/2)]
  rwa [abs_of_neg neg] at len

/-- A realization using the ambient primitive spectrum. -/
structure PrimitivePairs (l : ℕ → ℝ) (h : ℝ) where
  marked : Lift → Lift → Prop
  start : ∃ A B, marked A B
  simple : ∀ A B, marked A B → ∃ i, cosh (l i/2) = A.half
  crossed : ∀ A B, marked A B → A.crosses B
  boundary : ∀ A B, marked A B → |(A.boundary B).half| = cosh (h/2)
  swap : ∀ A B, marked A B → marked B A
  rotate : ∀ A B, marked A B → marked B (A.mul B).inv
  reverse : ∀ A B, marked A B → marked A B.inv

def PrimitivePairs.markings {l : ℕ → ℝ} {h : ℝ} (a : PrimitivePairs l h)
    (nz : 0 ≤ l 0) (sorted : Monotone l) (esc : ∀ r : ℝ, ∃ n, r ≤ l n) :
    Markings (l 0) h where
  slopes := Set.range (fun i => cosh (l i/2))
  finite b := by
    obtain ⟨n,hn⟩ := esc (4*b)
    apply ((Set.finite_Iio n).image (fun i => cosh (l i/2))).subset
    rintro x ⟨⟨i,rfl⟩,hx⟩
    refine ⟨i,?_,rfl⟩
    change i < n
    by_contra! hi
    change cosh (l i/2) ≤ b at hx
    rw [cosh_eq] at hx
    linarith only [sorted hi,hn,hx,add_one_le_exp (l i/2),exp_pos (-(l i/2))]
  sys x hx := by
    obtain ⟨i,rfl⟩ := hx
    exact Circuit.mono (by linarith only [nz]) (by linarith only [sorted (Nat.zero_le i)])
  marked := a.marked
  start := a.start
  simple := a.simple
  cuff A B p := A.cuff_of_crossing B h (a.crossed A B p) (a.boundary A B p)
  swap := a.swap
  rotate := a.rotate
  reverse := a.reverse

#print axioms PrimitivePairs.markings
end
end Klein.Short
