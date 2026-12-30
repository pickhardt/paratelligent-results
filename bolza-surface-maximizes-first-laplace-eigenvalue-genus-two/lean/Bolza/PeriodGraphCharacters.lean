import PeriodGraphRotation

/-! Rotation on the full marked cohomology. The two holomorphic columns
fix the action on the remaining subspace by conjugation. -/
namespace Bolza.PC.TurnData
open PeriodHodge (Cohom)
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000

variable {S : ℝ} (m : TurnData S)

private def e (i : Fin 2) : Cohom := (Pi.single i 1,0)

private theorem decomposition (v : Cohom) :
    v = v.1 0 • e 0 + v.1 1 • e 1 +
      v.2 0 • reflect (e 0) + v.2 1 • reflect (e 1) := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [e,reflect,Pi.single_apply]

private theorem reflect_smul (z : ℂ) (v : Cohom) :
    reflect (z • v) = conj z • reflect v := by
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [reflect]

private theorem hol (hs : 0 < S) (i : Fin 2) :
    m.pull (e i) = (zeta * I^i.val) • e i := by
  have nz : m.scale ≠ 0 := by
    intro h
    have a := m.size
    rw [h,norm_zero] at a
    linarith only [hs,a]
  have b : m.form i.val = m.scale • e i := by
    fin_cases i
    · change m.form 0 = m.scale • e 0
      rw [m.zero]
      refine Prod.ext ?_ ?_ <;> funext j <;> fin_cases j <;> simp [e,Pi.single_apply]
    · change m.form 1 = m.scale • e 1
      rw [m.one]
      refine Prod.ext ?_ ?_ <;> funext j <;> fin_cases j <;> simp [e,Pi.single_apply]
  have d := m.character i.val (by omega)
  rw [b,map_smul,smul_comm] at d
  exact (smul_right_injective Cohom nz) d

theorem action (hs : 0 < S) (v : Cohom) :
    m.pull v = zeta • rotate v := by
  have a : m.pull (e 0) = zeta • e 0 := by simpa using m.hol hs 0
  have b : m.pull (e 1) = (zeta * I) • e 1 := by simpa using m.hol hs 1
  have c : m.pull (reflect (e 0)) = (zeta * -I) • reflect (e 0) := by
    rw [m.realMap,a,reflect_smul,zeta_bar]
  have d : m.pull (reflect (e 1)) = (-zeta) • reflect (e 1) := by
    rw [m.realMap,b,reflect_smul,map_mul,zeta_bar,Complex.conj_I,
      mul_assoc,neg_mul_neg,Complex.I_mul_I,mul_neg_one]
  rw [congrArg m.pull (decomposition v),map_add,map_add,map_add,map_smul,map_smul,
    map_smul,map_smul,a,b,c,d]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [e,reflect,rotate,Pi.single_apply] <;> ring

theorem rotation (hs : 0 < S) (h : ℕ) (hh : h < 4) :
    rotate (m.form h) = (I^h) • m.form h := by
  have a := m.character h hh
  rw [m.action hs,mul_smul] at a
  exact smul_right_injective Cohom zeta_ne a

#print axioms rotation
end
end Bolza.PC.TurnData
