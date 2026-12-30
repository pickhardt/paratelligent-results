import JMMatrix

/-! Monomial conjugation in the induced eight-dimensional column. -/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace Gallery
open Column
open Column.Trial (backward inverseIndex signedPhase)

theorem cube : parameters 5 ^ 3 = 1 := by
  rw [parameters,geoPhase,← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 1
  push_cast
  ring

theorem residue (m : ℕ) : parameters 5 ^ (m%3) = parameters 5 ^ m := by
  have h := Nat.mod_add_div m 3
  calc
    _ = parameters 5 ^ (m%3 + 3*(m/3)) := by rw [pow_add,pow_mul,cube,one_pow,mul_one]
    _ = _ := by rw [h]

theorem bound (g : Column.G) (i : ℕ) : (g.perm i).2 ≤ 3 := by
  have h : ∀ j : Fin 7, [0,0,2,1,1,2,0][j.val]?.getD (0:ℕ) ≤ 3 := by decide
  simp only [Column.G.perm]
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

def phase (g : Column.G) (i : ℕ) := parameters 5 ^ (g.perm (inverseIndex g i)).2

theorem mixed (g : Column.G) (i j : ℕ) :
    phase g i * conj (phase g j) = parameters 5 ^ (backward g i j).2.2 := by
  let a := (g.perm (inverseIndex g i)).2
  let b := (g.perm (inverseIndex g j)).2
  have q : parameters 5 ^ b * conj (parameters 5 ^ b) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,parameters,norm_geoPhase]
    simp
  have t : b ≤ 3 := bound _ _
  have h : parameters 5 ^ (a+3-b) * parameters 5 ^ b = parameters 5 ^ a := by
    rw [← pow_add,Nat.sub_add_cancel (by omega),pow_add,cube,mul_one]
  change parameters 5 ^ a * conj (parameters 5 ^ b) = parameters 5 ^ ((a+3-b)%3)
  rw [residue,← h,mul_assoc,q,mul_one]

def orient (g : Column.G) : ℂ := if g.sign then 1 else -1

theorem real_sign (g : Column.G) : conj (orient g) = orient g := by
  unfold orient; split <;> simp

theorem stress (g : Column.G) (i j : ℕ) (x y u v : ℂ) :
    phase g i * x * conj (orient g * phase g j * v) +
      orient g * phase g i * y * conj (phase g j * u) =
    signedPhase g.sign (backward g i j).2.2 * (x*conj v + y*conj u) := by
  rw [map_mul,map_mul,real_sign,map_mul]
  have p : signedPhase g.sign (backward g i j).2.2 = orient g * (phase g i * conj (phase g j)) := by
    rw [mixed]
    unfold orient signedPhase
    split <;> simp
  rw [p]
  ring

#print axioms stress
end Gallery
end
end Klein.Stability
