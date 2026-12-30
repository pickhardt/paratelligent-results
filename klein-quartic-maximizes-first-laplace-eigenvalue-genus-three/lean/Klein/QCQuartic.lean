import NRCubic

/-! Six projective points distinguish conics on the Klein quartic.
The three coordinate points detect the square terms. The three cyclic
translates of (1,1,t), with t³+t+1 = 0, detect the mixed terms. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

abbrev Triple := Fin 3 → ℂ

def klein (p : Triple) := p 0 ^ 3 * p 1 + p 1 ^ 3 * p 2 + p 2 ^ 3 * p 0

def productAt (p : Triple) (j : Fin 6) := p (mono j).1 * p (mono j).2

theorem klein_smul (z : ℂ) (p : Triple) : klein (z • p) = z^4 * klein p := by
  simp only [klein, Pi.smul_apply, smul_eq_mul]
  ring

theorem product_smul (z : ℂ) (p : Triple) (j : Fin 6) :
    productAt (z • p) j = z^2 * productAt p j := by
  simp only [productAt, Pi.smul_apply, smul_eq_mul]
  ring

private theorem third_point :
    ∃ t : ℂ, 1 + t + t^3 = 0 ∧ 1 - t ≠ 0 ∧ 1 + 2*t ≠ 0 := by
  let f := fun t : ℝ => 1 + t + t^3
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ -2/3 by norm_num)
    cf.continuousOn (show 0 ∈ Set.Icc (f (-1)) (f (-2/3)) by constructor <;> norm_num [f])
  change 1 + u + u^3 = 0 at e
  have d : 1 - u ≠ 0 := by linarith only [hu.2]
  have s : 1 + 2*u ≠ 0 := by linarith only [hu.2]
  exact ⟨u, by exact_mod_cast e, by exact_mod_cast d, by exact_mod_cast s⟩

private theorem mixed_terms {t x y z : ℂ} (d : 1 - t ≠ 0) (s : 1 + 2*t ≠ 0)
    (u : x + y*t + z*t = 0) (v : x*t + y + z*t = 0) (w : x*t + y*t + z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have a : x = y := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (1-t)*(x-y)=0 by linear_combination u-v)).resolve_left d
  have b : x = z := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (1-t)*(x-z)=0 by linear_combination u-w)).resolve_left d
  rw [← a,← b] at u
  have c := (mul_eq_zero.mp (show (1+2*t)*x=0 by linear_combination u)).resolve_left s
  exact ⟨c,a.symm.trans c,b.symm.trans c⟩

theorem no_conic (c : Fin 6 → ℂ)
    (h : ∀ p : Triple, p ≠ 0 → klein p = 0 → ∑ j, c j * productAt p j = 0) :
    ∀ j, c j = 0 := by
  have a : c 0 = 0 := by
    have e := h ![1,0,0] (by intro e; simpa using congrFun e 0) (by simp [klein])
    simpa [Fin.sum_univ_succ, productAt, mono] using e
  have b : c 1 = 0 := by
    have e := h ![0,1,0] (by intro e; simpa using congrFun e 1) (by simp [klein])
    simpa [Fin.sum_univ_succ, productAt, mono] using e
  have f : c 2 = 0 := by
    have e := h ![0,0,1] (by intro e; simpa using congrFun e 2) (by simp [klein])
    simpa [Fin.sum_univ_succ, productAt, mono] using e
  obtain ⟨t,ht,d,s⟩ := third_point
  have u := h ![1,1,t] (by intro e; simpa using congrFun e 0) (by simpa [klein] using ht)
  have v := h ![t,1,1] (by intro e; simpa using congrFun e 1)
    (by simp [klein]; linear_combination ht)
  have w := h ![1,t,1] (by intro e; simpa using congrFun e 0)
    (by simp [klein]; linear_combination ht)
  simp [Fin.sum_univ_succ, productAt, mono, a, b, f, ← add_assoc] at u v w
  obtain ⟨j,k,l⟩ := mixed_terms d s (x:=c 3) (y:=c 4) (z:=c 5) u v w
  intro i
  fin_cases i <;> assumption

#print axioms no_conic
end
end Klein.Stability.Symmetry.Canonical
