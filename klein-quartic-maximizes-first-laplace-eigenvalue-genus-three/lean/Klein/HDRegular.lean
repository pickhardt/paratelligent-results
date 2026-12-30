import HDChord
import GDTrace
import Mathlib.Tactic.FinCases
/-! # Lifts of the reference quadrilaterals

Start in the symmetric twist strip and choose the reflection by
the sign at the first cuff. All three quadrilaterals retain their
own deck integers. The chord computation forces these integers to
vanish and all six signed twists to equal d. -/
namespace Klein.Pants
open Real Box Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

structure Regular (L : ℝ) (z : Point) where
  positive : 0 < L
  polygon : cosh (L/8) = 1/2 + cos (2*π/7)
  cuffs : ∀ p, z (cuff p) = L/2
  strip : ∀ p, |z (twist p)| ≤ L/2
  orientation : 0 ≤ z (twist 0)
  projection : ℕ → ℝ
  arc : ∀ i, 12 ≤ i → i < 15 → Fin 4 → Chord (L/8) (projection i)
  extra : ℕ → ℕ → ℤ
  join : ∀ i (hi : 12 ≤ i) (u : i < 15) (j : Fin 4),
    z (twist (edge i j.val)) + L*(extra i j.val:ℝ) =
      (arc i hi u j).x - (arc i hi u ⟨(j.val+3)%4,by omega⟩).y

namespace Regular
variable {L : ℝ} {z : Point} (a : Regular L z)

theorem hit (i : ℕ) (hi : 12 ≤ i) (u : i < 15) (j : Fin 4) :
    z (twist (edge i j.val)) = 2*(a.arc i hi u 0).x ∧ a.extra i j.val = 0 := by
  have p : 0 < L/8 := by linarith only [a.positive]
  have e := a.join i hi u j
  rw [Chord.reflect _ p, Chord.same _ (a.arc i hi u 0) p,
    Chord.same (a.arc i hi u ⟨(j.val+3)%4,by omega⟩) (a.arc i hi u 0) p] at e
  have lim := abs_le.mp (a.strip (edge i j.val))
  have r := abs_le.mp ((a.arc i hi u 0).radius p a.polygon).le
  have h : a.extra i j.val = 0 := by
    have m : (-1:ℝ) < (a.extra i j.val:ℝ) := by
      apply lt_of_mul_lt_mul_left _ a.positive.le
      linarith only [a.positive,e,lim,r]
    have n : (a.extra i j.val:ℝ) < 1 := by
      apply lt_of_mul_lt_mul_left _ a.positive.le
      linarith only [a.positive,e,lim,r]
    have lo : (-1:ℤ) < a.extra i j.val := by exact_mod_cast m
    have up : a.extra i j.val < 1 := by exact_mod_cast n
    omega
  rw [h,Int.cast_zero] at e
  exact ⟨by linarith only [e], h⟩

theorem zero (i : ℕ) (hi : 12 ≤ i) (u : i < 15) (j : ℕ) (hj : j < 4) :
    a.extra i j = 0 := (a.hit i hi u ⟨j,hj⟩).2

include a in
theorem first : z (twist 0) = L/8 := by
  have e := (a.hit 12 le_rfl (by decide) 0).1
  change z (twist 0) = _ at e
  rw [← abs_of_nonneg a.orientation,e]
  exact Chord.radius _ (by linarith only [a.positive]) a.polygon

include a in
theorem twists (p : ℕ) (hp : p < 6) : z (twist p) = L/8 := by
  have j0 (j : Fin 4) : z (twist (edge 12 j.val)) = z (twist 0) :=
    ((a.hit 12 le_rfl (by decide) j).1).trans ((a.hit 12 le_rfl (by decide) 0).1.symm)
  have j1 (j : Fin 4) : z (twist (edge 13 j.val)) = z (twist 0) :=
    ((a.hit 13 (by decide) (by decide) j).1).trans
      ((a.hit 13 (by decide) (by decide) 0).1.symm)
  rw [← a.first]
  interval_cases p
  · rfl
  · exact j1 3
  · exact j0 3
  · exact j0 1
  · exact j1 1
  · exact j0 2

def ref : Reference L z where
  nonnegative := a.positive.le
  polygon := a.polygon
  coordinates k := by
    split
    next h =>
      rw [← a.cuffs k.val]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt h).symm
    next h =>
      have p : k.val-6 < 6 := by omega
      rw [← a.twists _ p]
      congr 1
      apply Fin.ext
      simp only [twist,Nat.mod_eq_of_lt p]
      omega

#print axioms ref
end Regular
end
end Klein.Pants
