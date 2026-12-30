import NextProjectiveBase

/-! # Conjugating the eight directed side pairings

The words in the table have lengths one, two, and three. Writing
the imaginary unit as a parameter lets one calculation handle both
a word and its reflection in the real axis. The two longest words
also use the identity b² = -1. -/
namespace Bolza.Quasi.Mirrors.Oct
open Triangle (a)
open Complex (I)
noncomputable section
set_option maxHeartbeats 5400000
set_option maxRecDepth 13000
local notation "u" => (a:ℂ)
local notation "D" => ((1+u^2)*u)

private def step (s t : ℂ) (v : Pair) : Pair :=
  (v.1 + s*v.2,v.2 + t*v.1)

private def first (b : ℂ) := step (u*(1-b)) (u*(1+b))
private def second (b : ℂ) := step (b*D) (-b*D)
private def third (b : ℂ) := step (-u*(1+b)) (-u*(1-b))

private theorem s0 : slide 0 = step D D := by
  change step (dir 0) (dir 0) = _
  rw [dir0]

private theorem s1 : slide 1 = first I := by
  change step (dir 1) (dir 7) = _
  rw [dir1,dir7]
  rfl

private theorem s2 : slide 2 = second (-I) := by
  change step (dir 2) (dir 6) = _
  rw [dir2,dir6,second,neg_neg]

private theorem s3 : slide 3 = third I := by
  change step (dir 3) (dir 5) = _
  rw [dir3,dir5,third,neg_mul,neg_mul]

private theorem s4 : slide 4 = step (-D) (-D) := by
  change step (dir 4) (dir 4) = _
  rw [dir4]

private theorem s5 : slide 5 = third (-I) := by
  change step (dir 5) (dir 3) = _
  simp only [dir5,dir3,third,← sub_eq_add_neg,sub_neg_eq_add,neg_mul]

private theorem s6 : slide 6 = second I := by
  change step (dir 6) (dir 2) = _
  rw [dir6,dir2]
  rfl

private theorem s7 : slide 7 = first (-I) := by
  change step (dir 7) (dir 1) = _
  rw [dir7,dir1,first,← sub_eq_add_neg,sub_neg_eq_add]

private theorem opposite (c : ℂ) (v : Pair) :
    step (-c) (-c) (reflect v) = scaled 1 (reflect (step c c v)) := by
  simp only [step,reflect,scaled,Prod.mk.injEq]
  constructor <;> ring

private theorem first_pair (b : ℂ) (v : Pair) :
    first b (step (-D) (-D) (reflect v)) =
      scaled (u^2) (reflect (first (-b) v)) := by
  obtain ⟨x,y⟩ := v
  simp only [first,step,reflect,scaled,Prod.mk.injEq]
  constructor
  · linear_combination (u*b*y - u*y + x) * quartic
  · linear_combination (u*b*x + u*x - y) * quartic

private theorem third_pair (b : ℂ) (v : Pair) :
    step D D (third b (reflect v)) =
      scaled (u^2) (reflect (third (-b) v)) := by
  obtain ⟨x,y⟩ := v
  simp only [third,step,reflect,scaled,Prod.mk.injEq]
  constructor
  · linear_combination (u*b*y - u*y + x) * quartic
  · linear_combination (u*b*x + u*x - y) * quartic

private theorem triple (b : ℂ) (hb : b^2 = -1) (v : Pair) :
    first b (second b (third b (reflect v))) =
      scaled (-(u^4)) (reflect (second b v)) := by
  obtain ⟨x,y⟩ := v
  simp only [first,second,third,step,reflect,scaled,Prod.mk.injEq]
  constructor
  · linear_combination
      u^2 * (u^4*b*x - u^3*b*y + 2*u^3*y + u^2*b*x - 2*u^2*x - u*b*y + u*y - x) * hb +
      (-u^4*b*x - u^3*b*y - u^2*b*x + u*b*y - u*y + x) * quartic
  · linear_combination
      u^2 * (u^4*b*y - u^3*b*x - 2*u^3*x + u^2*b*y + 2*u^2*y - u*b*x - u*x + y) * hb +
      (-u^4*b*y - u^3*b*x - u^2*b*y + u*b*x + u*x - y) * quartic

theorem projective (j : Fin 8) : Projective j := by
  intro v
  fin_cases j
  · change slide 4 (reflect v) = scaled 1 (reflect (slide 0 v))
    rw [s4,s0]
    exact opposite D v
  · change slide 1 (slide 4 (reflect v)) = scaled (u^2) (reflect (slide 7 v))
    rw [s1,s4,s7]
    exact first_pair I v
  · change slide 1 (slide 6 (slide 3 (reflect v))) = scaled (-(u^4)) (reflect (slide 6 v))
    rw [s1,s6,s3]
    exact triple I Complex.I_sq v
  · change slide 0 (slide 3 (reflect v)) = scaled (u^2) (reflect (slide 5 v))
    rw [s0,s3,s5]
    exact third_pair I v
  · change slide 0 (reflect v) = scaled 1 (reflect (slide 4 v))
    rw [s0,s4]
    simpa only [neg_neg] using opposite (-D) v
  · change slide 0 (slide 5 (reflect v)) = scaled (u^2) (reflect (slide 3 v))
    rw [s0,s5,s3]
    simpa only [neg_neg] using third_pair (-I) v
  · change slide 7 (slide 2 (slide 5 (reflect v))) = scaled (-(u^4)) (reflect (slide 2 v))
    rw [s7,s2,s5]
    exact triple (-I) (by rw [neg_sq,Complex.I_sq]) v
  · change slide 7 (slide 4 (reflect v)) = scaled (u^2) (reflect (slide 1 v))
    rw [s7,s4,s1]
    simpa only [neg_neg] using first_pair (-I) v

#print axioms projective
end
end Bolza.Quasi.Mirrors.Oct
