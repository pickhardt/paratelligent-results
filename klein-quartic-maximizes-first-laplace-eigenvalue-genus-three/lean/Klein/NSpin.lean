import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Small representations are trivial
An operator with seventh power one that is conjugate to its cube has either all
six primitive seventh roots of unity as eigenvalues or none. In dimension at most
five it is the identity. -/
namespace Klein.Spin
open Module
noncomputable section

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem complex_rigid (T C B : End ℂ W) (h7 : T^7 = 1) (cb : C*B = 1) (bc : B*C = 1)
    (h3 : C*T*B = T^3) (d : finrank ℂ W < 6) : T = 1 := by
  by_contra ne
  let ω : ℂ := Complex.exp (2*Real.pi*Complex.I/7)
  have pω : IsPrimitiveRoot ω 7 := by simpa using Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have ω7 : ω^7 = 1 := pω.pow_eq_one
  -- the components of a vector that is not fixed
  let P (j : ℕ) : End ℂ W := ∑ k ∈ Finset.range 7, (ω^(j*(6*k))) • T^k
  have eig (j : ℕ) : T*P j = ω^j • P j := by
    simp only [P,Finset.mul_sum,Finset.smul_sum,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mul_add,smul_add,mul_smul_comm,smul_smul,←pow_succ',←pow_add]
    simp only [Nat.reduceAdd,Nat.reduceMul]
    rw [h7]
    have e (a b : ℕ) (h : a % 7 = b % 7) : ω^a = ω^b := by
      rw [←Nat.div_add_mod a 7,←Nat.div_add_mod b 7,h,pow_add,pow_add,pow_mul,pow_mul,ω7,one_pow,one_pow]
    rw [e (j+j*0) (j*36) (by omega),e (j+j*6) (j*0) (by omega),e (j+j*12) (j*6) (by omega),e (j+j*18) (j*12) (by omega),
      e (j+j*24) (j*18) (by omega),e (j+j*30) (j*24) (by omega),e (j+j*36) (j*30) (by omega)]
    simp only [mul_zero,pow_zero,pow_one]
    abel
  have total : ∑ j ∈ Finset.range 7, P j = (7:ℂ) • (1 : End ℂ W) := by
    have g (k : ℕ) (hk : k ∈ Finset.Ico 1 7) : ∑ j ∈ Finset.range 7, ω^(j*(6*k)) = 0 := by
      have p : ω^(6*k) ≠ 1 := fun h => by
        have := (pω.pow_eq_one_iff_dvd _).mp h
        obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
        omega
      have := geom_sum_mul (ω^(6*k)) 7
      rw [show (ω^(6*k))^7 = 1 by rw [←pow_mul,mul_comm (6*k) 7,pow_mul,ω7,one_pow],sub_self] at this
      have := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr p)
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [←pow_mul,mul_comm]
    simp only [P]
    rw [Finset.sum_comm]
    simp only [←Finset.sum_smul]
    have split : ∀ F : ℕ → End ℂ W, ∑ k ∈ Finset.range 7, F k = F 0+∑ k ∈ Finset.Ico 1 7, F k := fun F => by
      rw [show Finset.range 7 = Finset.Ico 0 7 from congrFun Finset.range_eq_Ico 7]
      exact Finset.sum_eq_sum_Ico_succ_bot (by norm_num) F
    rw [split]
    refine (congrArg₂ (·+·) rfl (Finset.sum_eq_zero fun k hk => by rw [g k hk,zero_smul])).trans ?_
    simp
  have some_root : ∃ j ∈ Finset.Ico 1 7, P j ≠ 0 := by
    refine Classical.byContradiction fun h => ?_
    have h : ∀ j ∈ Finset.Ico 1 7, P j = 0 := fun j hj => Classical.byContradiction fun k => h ⟨j,hj,k⟩
    rw [show Finset.range 7 = Finset.Ico 0 7 from congrFun Finset.range_eq_Ico 7,Finset.sum_eq_sum_Ico_succ_bot (by norm_num),Finset.sum_eq_zero h,add_zero] at total
    have := eig 0
    rw [total,pow_zero,one_smul,mul_smul_comm,mul_one] at this
    exact ne (smul_right_injective _ (by norm_num : (7:ℂ) ≠ 0) this)
  obtain ⟨j,hj,nz⟩ := some_root
  obtain ⟨j1,j7⟩ := Finset.mem_Ico.mp hj
  obtain ⟨v,hv⟩ : ∃ v, P j v ≠ 0 := by
    refine Classical.byContradiction fun h => nz (LinearMap.ext fun v => ?_)
    exact Classical.byContradiction fun k => h ⟨v,k⟩
  -- conjugation moves the eigenvector
  have move (a : ℕ) (x : W) (hx : T x = ω^a • x) : T (B x) = ω^(3*a) • B x := by
    have p3 : (T^3) x = ω^(3*a) • x := by
      have e2 : (T^3) x = T (T (T x)) := rfl
      rw [e2,hx,map_smul,hx,map_smul,map_smul,hx,smul_smul,smul_smul]; congr 1; ring
    have q : T*B = B*T^3 := by rw [←h3,←mul_assoc,←mul_assoc,bc,one_mul]
    have := LinearMap.congr_fun q x
    change T (B x) = B ((T^3) x) at this
    rw [this,p3,map_smul]
  have injB (x : W) (hx : x ≠ 0) : B x ≠ 0 := fun h => hx (by
    have := LinearMap.congr_fun cb x
    change C (B x) = x at this
    rw [←this,h,map_zero])
  have chain (n : ℕ) : ∃ x : W, x ≠ 0 ∧ T x = ω^(3^n*j) • x := by
    induction n with
    | zero => exact ⟨P j v,hv,by simpa using LinearMap.congr_fun (eig j) v⟩
    | succ n ih =>
      obtain ⟨x,hx,e⟩ := ih
      exact ⟨B x,injB x hx,by rw [move _ x e]; congr 2; ring⟩
  choose x hx ex using chain
  have indep : LinearIndependent ℂ (fun n : Fin 6 => x n) := by
    refine Module.End.eigenvectors_linearIndependent' T (fun n : Fin 6 => ω^(3^(n:ℕ)*j)) ?_ _ fun n =>
      Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (ex n),hx n⟩
    intro a b h
    have red (m : ℕ) : ω^m = ω^(m%7) := by
      conv_lhs => rw [←Nat.div_add_mod m 7,pow_add,pow_mul,ω7,one_pow,one_mul]
    simp only at h
    rw [red,red (3^(b:ℕ)*j)] at h
    have := pω.pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) h
    clear h red ex hx x
    interval_cases j <;> revert this <;> revert a b <;> decide
  have := indep.fintype_card_le_finrank
  simp at this; omega

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
open scoped TensorProduct

theorem rigid (T C B : End ℝ V) (h7 : T^7 = 1) (cb : C*B = 1) (bc : B*C = 1)
    (h3 : C*T*B = T^3) (d : finrank ℝ V < 6) : T = 1 := by
  let f := Module.End.baseChangeHom ℝ ℂ V
  have k : f T = 1 := complex_rigid (f T) (f C) (f B) (by rw [←map_pow,h7,map_one]) (by rw [←map_mul,cb,map_one])
    (by rw [←map_mul,bc,map_one]) (by rw [←map_mul,←map_mul,h3,map_pow]) (by rwa [finrank_baseChange])
  apply LinearMap.ext; intro x
  have h := LinearMap.congr_fun k ((1:ℂ) ⊗ₜ[ℝ] x)
  change (LinearMap.baseChange ℂ T) ((1:ℂ) ⊗ₜ[ℝ] x) = (1:ℂ) ⊗ₜ[ℝ] x at h
  rw [LinearMap.baseChange_tmul] at h
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A:=ℝ) (B:=ℂ) V h

#print axioms rigid
end
end Klein.Spin
