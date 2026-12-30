import QSMean

/-! A diagonal automorphism with three distinct eigenvalues and a
three-cycle force the invariant Hermitian matrix to be scalar. -/
namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

theorem distinct {z : ℂ} (e : z^7=1) (f : z ≠ 1) : Function.Injective ![z,z^4,z^2] := by
  have q : z ≠ 0 := by intro k; rw [k] at e;norm_num at e
  have t : z^2 ≠ z := by
    intro h
    apply f
    apply mul_left_cancel₀ q
    rw [← sq,h,mul_one]
  have r : z^4 ≠ z := by
    intro h
    apply f
    calc
      z = (z^3)^2 * z := by
        have h' : z^3 = 1 := mul_right_cancel₀ q (by rw [← pow_succ,h,one_mul])
        rw [h',one_pow,one_mul]
      _ = 1 := by rw [← pow_mul,← pow_succ];exact e
  have s : z^4 ≠ z^2 := by
    intro h
    apply f
    have h' : z^2 = 1 := mul_right_cancel₀ (pow_ne_zero 2 q) (by rw [← pow_add,h,one_mul])
    rw [show z^7=(z^2)^3*z by ring,h',one_pow,one_mul] at e
    exact e
  intro i j
  fin_cases i <;> fin_cases j <;> simp [r,t,s,Ne.symm r,Ne.symm t,Ne.symm s]

theorem diagonal_lift (d : Fin 3 → ℂ) (B : M) (i j : Fin 3) :
    liftM (diag3 d) B i j = d i * B i j * conj (d j) := by
  simp [liftM,diag3,mult,dagger,apply_ite (starRingEnd ℂ)]

theorem cycle_lift (B : M) (i j : Fin 3) :
    liftM cycle B i j = B (i+1) (j+1) := by
  simp [liftM,cycle,mult,dagger]

namespace MarkedAction
variable (a : MarkedAction)

theorem nontrivial : ∃ u ∈ group, u.sign = true ∧ a.A u ≠ one := by
  obtain ⟨u,hu,s,h⟩ := a.cyclic
  refine ⟨u,hu,s,?_⟩
  rw [h]
  intro e
  have y := congrFun (congrFun e 0) 1
  simp +decide [cycle,one] at y

theorem diagonal_ne (i : Fin 3) : a.mean i i ≠ 0 := by
  intro e
  have p := a.diagonal_positive i
  rw [e,Complex.zero_re] at p
  exact (lt_irrefl _) p

theorem perpendicular (i j : Fin 3) (ne : i ≠ j) : a.mean i j = 0 := by
  obtain ⟨u,m,s,z,root,h,f⟩ := a.diagonal
  have e := a.invariant m s
  rw [f,seventh] at e
  let d := ![z,z^4,z^2]
  have h1 (i : Fin 3) (p : a.mean i j ≠ 0) : d i * conj (d j) = 1 := by
    have t := congrFun (congrFun e i) j
    rw [diagonal_lift] at t
    apply mul_right_cancel₀ p
    rw [one_mul,mul_right_comm]
    exact t
  by_contra p
  apply ne
  apply distinct root h
  have j1 := h1 j (a.diagonal_ne _)
  have k : conj (d j) ≠ 0 := by
    intro k; rw [k,mul_zero] at j1; exact zero_ne_one j1
  exact mul_right_cancel₀ k ((h1 i p).trans j1.symm)

theorem constant (i : Fin 3) : a.mean i i = a.mean 0 0 := by
  obtain ⟨u,hu,s,h⟩ := a.cyclic
  have e := a.invariant hu s
  rw [h] at e
  have step (j : Fin 3) : a.mean (j+1) (j+1) = a.mean j j :=
    (cycle_lift _ j j).symm.trans (congrFun (congrFun e j) j)
  fin_cases i
  · rfl
  · exact step 0
  · exact (step 1).trans (step 0)

theorem scalar (i j : Fin 3) : a.mean i j = a.mean 0 0 * one i j := by
  by_cases e : i=j
  · subst j; simp [one,a.constant i]
  · simp [one,a.perpendicular i j e,e]

theorem unitary (u : Column.G) (m : u ∈ group) (s : u.sign = true) :
    mult (a.A u) (dagger (a.A u)) = one := by
  have e := a.invariant m s
  have l : mult (a.A u) a.mean = fun i j => a.mean 0 0 * a.A u i j := by
    funext i j
    unfold mult
    simp_rw [fun k => a.scalar k j]
    simp [one,mul_comm]
  rw [liftM,l] at e
  funext i j
  apply mul_left_cancel₀ (a.diagonal_ne 0)
  rw [← a.scalar i j]
  have t := congrFun (congrFun e i) j
  simpa only [mult,mul_assoc,mul_sum] using t

def representation : Action where
  A := a.A
  identity := a.identity
  action := a.action
  unitary := a.unitary
  nontrivial := a.nontrivial

def special : Special := a.representation.special
#print axioms special
end MarkedAction
end
end Klein.Stability.Symmetry.Canonical
