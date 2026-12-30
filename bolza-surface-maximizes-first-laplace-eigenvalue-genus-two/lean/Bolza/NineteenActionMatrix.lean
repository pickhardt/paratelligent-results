import EighteenModesGram

/-! # Three real representations of the Bolza symmetries

The generators are reflection in the real axis, clockwise rotation by
π/4, and reflection across the circular side of the triangle. On the
four-dimensional family the two angular frequencies are 1 and 3.
The pointwise norm is invariant for any word in the generators.
-/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000
abbrev Mat (d : ℕ) := Fin 3 → (Fin d → ℝ) → Fin d → ℝ

def c := (Real.sqrt 6 + Real.sqrt 2)/4
def s := (Real.sqrt 6 - Real.sqrt 2)/4
def r := Real.sqrt 2/2
def e := Real.sqrt 3/2

theorem cs : c^2+s^2 = 1 := by
  unfold c s
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem hs : s ≠ 0 := ne_of_gt (by
  unfold s
  exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))) (by norm_num))

theorem rr : r^2 = 1/2 := by
  unfold r
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem ee : (-(1/2:ℝ))^2+e^2 = 1 := by
  unfold e
  rw [div_pow (Real.sqrt 3),Real.sq_sqrt (by norm_num)]
  norm_num

def T : Mat 3 := fun i v =>
  if i = 0 then ![v 0,-v 1,v 2] else
  if i = 1 then ![v 1,-v 0,v 2] else
  ![-v 2,v 1,-v 0]

def U : Mat 4 := fun i v =>
  if i = 0 then ![v 0,-v 1,v 2,-v 3] else
  if i = 1 then ![r*v 0+r*v 1,(-r)*v 0+r*v 1,(-r)*v 2+r*v 3,(-r)*v 2+(-r)*v 3] else
  ![c*v 0+s*v 2,s*v 1+c*v 3,s*v 0-c*v 2,c*v 1-s*v 3]

def E : Mat 2 := fun i v =>
  if i = 0 then v else
  if i = 1 then ![v 0,-v 1] else
  ![(-(1/2))*v 0+e*v 1,e*v 0+(1/2)*v 1]

variable {d : ℕ}
def Orth (M : Mat d) : Prop := ∀ i v, (∑ k, M i v k ^ 2) = ∑ k, v k ^ 2

private theorem pair {a b : ℝ} (h : a^2+b^2 = 1) (x y : ℝ) :
    (a*x + b*y)^2 + (b*x - a*y)^2 = x^2+y^2 := by
  linarith only [congrArg (fun u : ℝ => u*(x^2+y^2)) h]

private theorem Three (x y z : ℝ) : ![x,y,z] 2 = z := rfl
private theorem Four (x y z w : ℝ) : ![x,y,z,w] 2 = z := rfl
private theorem Last (x y z w : ℝ) : ![x,y,z,w] 3 = w := rfl

theorem orthT : Orth T := by
  intro i v
  fin_cases i <;> norm_num [Fin.sum_univ_three,T,Three] <;> ring

theorem orthU : Orth U := by
  intro i v
  fin_cases i <;> norm_num [Fin.sum_univ_four,U,Four,Last]
  · linarith only [congrArg (fun u : ℝ => u*(v 0^2+v 1^2+v 2^2+v 3^2)) rr]
  · linarith only [pair cs (v 0) (v 2),pair (show s^2+c^2 = 1 by rw [add_comm,cs]) (v 1) (v 3)]

theorem orthE : Orth E := by
  intro i v
  fin_cases i <;> norm_num [Fin.sum_univ_two,E]
  linarith only [pair ee (v 0) (v 1)]

def transform (M : Mat d) : List (Fin 3) → (Fin d → ℝ) → Fin d → ℝ
  | [],v => v
  | i::w,v => M i (transform M w v)

theorem transform_sq {M : Mat d} (h : Orth M) (w : List (Fin 3)) (v : Fin d → ℝ) :
    (∑ i, transform M w v i ^ 2) = ∑ i, v i ^ 2 := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (h i (transform M w v)).trans ih

#print axioms orthT
#print axioms orthU
#print axioms orthE
#print axioms transform_sq
end
end Bolza.Quasi.Mirrors
