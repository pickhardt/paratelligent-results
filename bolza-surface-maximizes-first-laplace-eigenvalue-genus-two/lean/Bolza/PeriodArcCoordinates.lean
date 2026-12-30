import PeriodApplication
import PeriodSymTurn

/-! The normalized holomorphic basis and its conjugate define all four
period columns. For the second-kind forms, the rotation character fixes
which conjugate column occurs, and the initial period fixes its scalar. -/
namespace Bolza.PC.Fixed
open PeriodHodge (Cohom)
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def scale : ℂ := (Real.sqrt normalization : ℂ)

theorem size : ‖scale‖^2 = normalization := by
  rw [scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
  exact le_trans (by norm_num) size_lower

theorem scale_ne : scale ≠ 0 := by
  intro h
  have e := size
  rw [h,norm_zero] at e
  linarith only [e,size_lower]

def periods : Cohom →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun v i := (v.1 0 * (circles i).period 0 0 + v.1 1 * (circles i).period 1 0 +
    v.2 0 * conj ((circles i).period 0 0) + v.2 1 * conj ((circles i).period 1 0)) / scale
  map_add' := by
    intro v w
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' := by
    intro a v
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem real_periods (v : Cohom) : periods (reflect v) = fun i => conj (periods v i) := by
  funext i
  simp [periods,reflect,scale]
  ring

def form : ℕ → Cohom
  | 0 => (Pi.single 0 scale,0)
  | 1 => (Pi.single 1 scale,0)
  | 2 => (0,Pi.single 1 (scale * round.period 2 0 / conj (round.period 1 0)))
  | 3 => (0,Pi.single 0 (scale * round.period 3 0 / conj (round.period 0 0)))
  | _ => 0

theorem zero : form 0 = (Pi.single 0 scale,0) := rfl
theorem one : form 1 = (Pi.single 1 scale,0) := rfl

private theorem anti (nonzero : ∀ h : ℕ, round.period h 0 ≠ 0)
    (i : Fin 4) (j k : ℕ) (hk : conj (zeta * I^j) = zeta * I^k) :
    scale * round.period k 0 / conj (round.period j 0) * conj ((circles i).period j 0) /
      scale = (circles i).period k 0 := by
  rw [circles_period,circles_period,map_mul,map_pow,hk]
  have nz : conj (round.period j 0) ≠ 0 := (map_ne_zero _).mpr (nonzero j)
  field_simp [scale_ne]
  ring

theorem reference (nonzero : ∀ h : ℕ, round.period h 0 ≠ 0) (i : Fin 4) :
    periods (form i.val) = Cycle.reference circles i := by
  funext v
  fin_cases i <;> simp [periods,form,Cycle.reference,Pi.single_apply]
  · field_simp [scale_ne]
  · field_simp [scale_ne]
  · apply anti nonzero
    rw [map_mul,zeta_bar,pow_one,Complex.conj_I,mul_assoc,neg_mul_neg,pow_two]
  · apply anti nonzero
    rw [pow_zero,mul_one,zeta_bar,pow_succ,Complex.I_sq,neg_one_mul]

#print axioms reference
#print axioms real_periods

end
end Bolza.PC.Fixed
