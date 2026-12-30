import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-! Alternating expansion of a skew pairing on a list.
Deleting two entries in opposite orders gives opposite signs. This
identity proves alternation without any assumption on the rank. -/
namespace Klein.Pf.Pairing
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {V : Type}

/-- The alternating sum of f at a deleted entry times F on the remainder. -/
def remove (f : V → ℤ) (F : List V → ℤ) : List V → ℤ
  | [] => 0
  | y :: ys => f y * F ys - remove f (fun l => F (y::l)) ys

theorem remove_zero (f : V → ℤ) (xs : List V) : remove f (fun _ => 0) xs = 0 := by
  induction xs <;> simp [remove, *]

theorem remove_combo (f : V → ℤ) (c : ℤ) (F G : List V → ℤ) (xs : List V) :
    remove f (fun l => c * F l - G l) xs = c * remove f F xs - remove f G xs := by
  induction xs generalizing F G with
  | nil => simp [remove]
  | cons a xs ih =>
    rw [remove, remove, remove, ih (fun l => F (a::l)) (fun l => G (a::l))]
    ring

theorem remove_twice (f g : V → ℤ) (F : List V → ℤ) (xs : List V) :
    remove f (remove g F) xs = -remove g (remove f F) xs := by
  induction xs generalizing F with
  | nil => rfl
  | cons a xs ih =>
    simp only [remove]
    rw [remove_combo,remove_combo,ih (fun l => F (a::l))]
    ring

def Alternates (F : List V → ℤ) : Prop :=
  ∀ p a b xs, F (p ++ a :: b :: xs) = - F (p ++ b :: a :: xs)

theorem remove_neg (f : V → ℤ) (F G : List V → ℤ) (xs : List V)
    (h : ∀ l, F l = - G l) : remove f F xs = -remove f G xs := by
  induction xs generalizing F G with
  | nil => rfl
  | cons a xs ih =>
    rw [remove,remove,h,ih _ (fun l => G (a::l)) (fun l => h (a::l))]
    ring

theorem remove_swap (f : V → ℤ) {F : List V → ℤ} (h : Alternates F) :
    Alternates (remove f F) := by
  intro p a b xs
  induction p generalizing F with
  | nil =>
    simp only [List.nil_append,remove]
    rw [remove_neg f (fun l => F (a::b::l)) (fun l => F (b::a::l)) xs (fun l => h [] a b l)]
    ring
  | cons y p ih =>
    have ha : Alternates (fun l => F (y::l)) := fun r => h (y::r)
    simp only [List.cons_append,remove]
    rw [h p a b xs,ih ha]
    ring

/-- Recursive Pfaffian in which the labels themselves are vectors. -/
def value (B : V → V → ℤ) : ℕ → List V → ℤ
  | 0, xs => if xs.isEmpty then 1 else 0
  | _+1, [] => 0
  | k+1, x::xs => remove (B x) (value B k) xs

theorem alternate {B : V → V → ℤ} (skew : ∀ x y, B x y = -B y x) (k : ℕ) :
    Alternates (value B k) := by
  induction k with
  | zero =>
    intro p a b xs
    cases p <;> simp [value]
  | succ k ih =>
    intro p a b xs
    cases p with
    | cons y p => exact remove_swap (B y) ih p a b xs
    | nil =>
      rw [List.nil_append,List.nil_append,value,value,remove,remove,skew a b]
      cases k with
      | zero => simp [value,remove_zero]; split <;> simp
      | succ k =>
        simp only [value]
        rw [remove_twice (B a) (B b)]
        ring

#print axioms alternate
end Klein.Pf.Pairing
