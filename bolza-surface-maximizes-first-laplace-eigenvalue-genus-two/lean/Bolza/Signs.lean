import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Subdivision on the positive quadrant for homogeneous integer polynomials.
The list [a,b,c] represents a*y^2 + b*x*y + c*x^2. -/
namespace Signs
set_option maxHeartbeats 1500000

noncomputable def ev (p : List ℤ) (x y : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: q => a*y^q.length + x*ev q x y

theorem append (p : List ℤ) (a : ℤ) (x y : ℝ) :
    ev (p ++ [a]) x y = y * ev p x y + a * x^p.length := by
  induction p with
  | nil => simp [ev]
  | cons b q ih =>
    simp only [List.cons_append, ev, ih, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      pow_succ]
    ring

theorem reflect (p : List ℤ) (x y : ℝ) : ev p.reverse x y = ev p y x := by
  induction p with
  | nil => rfl
  | cons a q ih => rw [List.reverse_cons, append, List.length_reverse, ih, ev, add_comm]

/-- Given coefficient c and a tail representing f, compute the coefficients
of c*y^n + (2*x+y)*f. -/
def step (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: q => (c+a) :: step (2*a) q

@[simp] theorem step_len (c : ℤ) (p : List ℤ) :
    (step c p).length = p.length + 1 := by
  induction p generalizing c with
  | nil => rfl
  | cons a q ih => simp [step, ih]

theorem step_ev (c : ℤ) (p : List ℤ) (x y : ℝ) :
    ev (step c p) x y = c*y^p.length + (2*x+y)*ev p x y := by
  induction p generalizing c with
  | nil => simp [step, ev]
  | cons a q ih =>
    simp only [step, ev, step_len, List.length_cons, ih, Int.cast_add,
      Int.cast_mul, Int.cast_ofNat, pow_succ]
    ring

def right : List ℤ → List ℤ
  | [] => []
  | a :: p => step a (right p)

@[simp] theorem right_len (p : List ℤ) : (right p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a q ih => simp [right, ih]

theorem right_ev (p : List ℤ) (x y : ℝ) :
    ev (right p) x y = ev p (2*x+y) y := by
  induction p with
  | nil => rfl
  | cons a q ih => rw [right, step_ev, ih, right_len, ev]

def Good (p : List ℤ) : Prop := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ ev p x y

theorem glue {p : List ℤ} (hr : Good (right p)) (hl : Good (right p.reverse)) :
    Good p := by
  intro x y hx hy
  rcases le_total y x with h | h
  · have H := hr ((x-y)/2) y (by linarith) hy
    rwa [right_ev, show 2*((x-y)/2)+y=x by ring] at H
  · have H := hl ((y-x)/2) x (by linarith) hx
    rwa [right_ev, reflect, show 2*((y-x)/2)+x=y by ring] at H

def ready : List ℤ → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && ready p

theorem ready_sound {p : List ℤ} (h : ready p = true) : Good p := by
  induction p with
  | nil => intro x y _ _; exact le_refl _
  | cons a q ih =>
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x y hx hy
    rw [ev]
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    exact add_nonneg (mul_nonneg ha (pow_nonneg hy _)) (mul_nonneg hx (ih h.2 x y hx hy))

def check : Nat → List ℤ → Bool
  | 0, p => ready p
  | n+1, p => ready p || (check n (right p) && check n (right p.reverse))

theorem sound (n : Nat) (p : List ℤ) (ok : check n p = true) : Good p := by
  induction n generalizing p with
  | zero => exact ready_sound ok
  | succ n ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with h | ⟨h,k⟩
    · exact ready_sound h
    · exact glue (ih _ h) (ih _ k)

end Signs
