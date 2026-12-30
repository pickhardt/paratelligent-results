import FourteenTensorChart
import FourteenWeights

/-! Transfer the two bracket forms to the normalized affine model.
The orthonormal polynomials remain the same. Only the columns of
the coefficient synthesis map change, by the pullback weights 3 and 1. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def weightDiag (t : ℂ) : Change where
  toFun x i := (if i then t else t^3) * x i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def rediag (C : Change) (t : ℂ) : Change := C.comp (weightDiag t)

theorem rediag_apply (C : Change) (t : ℂ) (x : Pair ℂ) :
    rediag C t x = C (fun i => if i then t*x true else t^3*x false) := by
  change C (weightDiag t x) = _
  apply congrArg C
  funext i
  cases i <;> rfl

theorem monic_rediag (C : Change) (t : ℂ) (z : Pair ℂ) (i : Bool) :
    monic (rediag C t) z i = (if i then t else t^3) * monic C z i := by
  change contract z id (C (weightDiag t (unit i))) = _
  rw [dot]
  cases i <;> simp [contract,weightDiag,unit,mul_comm]

def BracketForms.normalized {p : Quintic} {r v : ℝ} (b : BracketForms p r v)
    {t : ℂ} (ht : t ≠ 0) (h : (t^2)^4 = -p.d) : BracketForms (p.normalized t) r v where
  C := rediag b.C t
  R₃ := b.R₃
  R₅ := b.R₅
  r_nonneg := b.r_nonneg
  v_nonneg := b.v_nonneg
  norm₃ := b.norm₃
  norm₅ := b.norm₅
  third z := by
    rw [b.third]
    simp only [monic_rediag, Bool.false_eq_true, if_false, if_true]
    exact congrArg (fun x : ℂ => -40 * x)
      (p.normalized_third ht (monic b.C z false) (monic b.C z true)).symm
  fifth z := by
    rw [b.fifth]
    simp only [monic_rediag, Bool.false_eq_true, if_false, if_true]
    exact (p.normalized_fifth ht h (monic b.C z false) (monic b.C z true)).symm

@[simp] theorem BracketForms.normalized_C {p : Quintic} {r v : ℝ}
    (b : BracketForms p r v) {t : ℂ} (ht : t ≠ 0) (h : (t^2)^4 = -p.d) :
    (b.normalized ht h).C = rediag b.C t := rfl

#print axioms rediag_apply
#print axioms monic_rediag
#print axioms BracketForms.normalized
#print axioms BracketForms.normalized_C
end
end Bolza.ChartTensor
