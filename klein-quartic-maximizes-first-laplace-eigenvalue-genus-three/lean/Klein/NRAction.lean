import NRGram
import Mathlib.Tactic.FinCases

/-! A two-colored action preserving point-line incidence acts in the
deleted module. Trace is computed by counting fixed points in the
preserving case and incidences in the reversing case. -/

namespace Klein.Stability.Symmetry.Fano
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000

def point (x : P) : Vertex := (false,x)
def image (s : Bool) (g : Vertex → Vertex) (i : V) : Vec V :=
  combo (fun x => U x i) (fun x => W s (g (point x)))

theorem pair (s : Bool) (g h r : Vertex → Vertex)
    (a : ∀ x y, K s (g x) (g y) = K s x y)
    (e : ∀ y, g (r y) = h y) (i j : V) :
    dot (image s g i) (image s h j) = image s r j i := by
  have f (x y : P) : dot (W s (g (point x))) (W s (h (point y))) =
      dot (U x) (W s (r (point y))) := by
    change _ = dot (W s (point x)) _
    rw [kernel,← e,kernel,a]
  rw [image,image,gram,sum_comm,image,combo]
  apply sum_congr rfl
  intro y _
  rw [← resolve i (W s (r (point y))),mul_sum]
  exact sum_congr rfl fun x _ => by rw [f];ring

def checkPoint (x : P) (u : Vertex) : ℕ :=
  if u.1 then edge (point x) u else if x=u.2 then 1 else 0

def count (g : Vertex → Vertex) := ∑ x : P, checkPoint x (g (point x))

def expect (k : Fin 9) : Bool × ℕ :=
  if k=0 then (false,7) else if k=1 then (false,3) else
  if k=2 ∨ k=5 then (true,3) else if k=6 then (false,0) else
  if k=7 then (true,5) else if k=8 then (true,1) else (false,1)

def calcTrace (s b : Bool) (n : ℝ) := if b then factor s * (n - 3) else n - 1

theorem readWeight (s : Bool) (k : Fin 9) :
    calcTrace s (expect k).1 (expect k).2 = weight s k := by
  cases s <;> fin_cases k <;> simp +decide [weight,expect,calcTrace,factor] <;> ring

def good (g : Vertex → Vertex) (k : Fin 9) : Prop :=
  count g = (expect k).2 ∧ ∀ x, (g (point x)).1 = (expect k).1

theorem character (s : Bool) (g : Vertex → Vertex) (k : Fin 9) (h : good g k) :
    ∑ i, image s g i i = weight s k := by
  simp only [image,combo]
  rw [sum_comm,← readWeight,← h.1]
  change (∑ x, dot (W s (point x)) (W s (g (point x)))) = _
  simp only [kernel,count, Nat.cast_sum]
  by_cases e : (expect k).1 = true
  · have t (x : P) := (h.2 x).trans e
    simp only [K,checkPoint,t,calcTrace,e]
    simp [point,sum_sub_distrib,← mul_sum]
    left
    ring
  · have v : (expect k).1 = false := Bool.eq_false_iff.mpr e
    have t (x : P) := (h.2 x).trans v
    simp only [K,checkPoint,t,calcTrace,v]
    simp [point,sum_sub_distrib,delta]
 

#print axioms character

end
end Klein.Stability.Symmetry.Fano

