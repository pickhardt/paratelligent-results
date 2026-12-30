import FourteenTensorData

/-! Identify the diagonal evaluations of the actual ordered tensors
with the two homogeneous bracket polynomials after the basis change.
A contraction in one slot is pulled through all other slots. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

def contract {A : Type} (z : Pair ℂ) (f : A → ℂ) (x : Pair A) :=
  z false * f (x false) + z true * f (x true)

def unit (i j : Bool) : ℂ := if i = j then 1 else 0

/-- Values of the two monic forms from orthonormal values z.
This is the transpose of the coefficient synthesis map. -/
def monic (C : Change) (z : Pair ℂ) (i : Bool) := contract z id (C (unit i))

theorem splitPair (x : Pair ℂ) :
    x = x false • unit false + x true • unit true := by
  funext i
  cases i <;> simp [unit]

theorem dot (C : Change) (z : Pair ℂ) (x : Pair ℂ) :
    contract z id (C x) = contract (monic C z) id x := by
  have q : C x = x false • C (unit false) + x true • C (unit true) :=
    (congrArg C (splitPair x)).trans (by rw [map_add,map_smul,map_smul])
  rw [q]
  simp only [monic,contract,id_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {A : Type} {f : A → ℂ} {z w : Pair ℂ} {F : Pair A → Pair A}

theorem commute (u v : Pair ℂ) (f : A → ℂ) (x : Pair (Pair A)) :
    contract u (contract v f) x =
      contract v (contract u f) (fun j i => x i j) := by
  simp only [contract]
  ring

theorem slide (h : ∀ x, contract z f (F x) = contract w f x) :
    ∀ x, contract z (contract z f) (lift F x) = contract w (contract z f) x := by
  intro x
  rw [commute z z f,commute w z f x]
  change contract z (contract z f) (fun j => F (fun i => x i j)) = _
  unfold contract at h
  simp only [contract,h]

def diagonal₂ (z : Pair ℂ) := contract z (contract z id)
def diagonal₃ (z : Pair ℂ) := contract z (diagonal₂ z)
def diagonal₄ (z : Pair ℂ) := contract z (diagonal₃ z)

theorem adapt_diag₂ (C : Change) (z : Pair ℂ) (x : Pair (Pair ℂ)) :
    diagonal₂ z (adapt₂ C x) = diagonal₂ (monic C z) x := by
  unfold diagonal₂ adapt₂
  rw [slide (F := C) (dot C z)]
  exact congrArg (contract (monic C z) id) (funext (fun i => dot C z (x i)))

theorem adapt_diag₃ (C : Change) (z : Pair ℂ) (x : Pair (Pair (Pair ℂ))) :
    diagonal₃ z (adapt₃ C x) = diagonal₃ (monic C z) x := by
  change contract z (contract z (contract z id)) (lift (lift C) (fun i => adapt₂ C (x i))) = _
  rw [slide (slide (F := C) (dot C z))]
  exact congrArg (contract (monic C z) id) (funext (fun i => adapt_diag₂ C z (x i)))

theorem adapt_diag₄ (C : Change) (z : Pair ℂ) (x : Pair (Pair (Pair (Pair ℂ)))) :
    diagonal₄ z (adapt₄ C x) = diagonal₄ (monic C z) x := by
  change contract z (contract z (contract z (contract z id)))
    (lift (lift (lift C)) (fun i => adapt₃ C (x i))) = _
  rw [slide (slide (slide (F := C) (dot C z)))]
  exact congrArg (contract (monic C z) id) (funext (fun i => adapt_diag₃ C z (x i)))

theorem third_diagonal (p : Quintic) (C : Change) (z : Pair ℂ) :
    diagonal₂ z (adapt₂ C (third p)) =
      let u := monic C z false
      let v := monic C z true
      (-40) * (p.σ*v^2 + p.τ*u*v + p.υ*u^2) := by
  rw [adapt_diag₂]
  simp only [diagonal₂,contract,id_eq,third]
  ring

theorem fifth_diagonal (p : Quintic) (n₂ : ℂ) (C : Change) (z : Pair ℂ) :
    diagonal₄ z (adapt₄ C (fifth p n₂)) =
      let u := monic C z false
      let v := monic C z true
      p.n4*v^4 + p.n3*u*v^3 + n₂*u^2*v^2 + p.n1*u^3*v + p.n0*u^4 := by
  rw [adapt_diag₄]
  norm_num [diagonal₄,diagonal₃,diagonal₂,contract,fifth]
  ring

#print axioms third_diagonal
#print axioms fifth_diagonal
end
end Bolza.ChartTensor
