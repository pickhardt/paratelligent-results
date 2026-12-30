import JMMatrix
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

open Column
open Column.Trial (stressFields stress backward signedPhase banks)
open ComplexColumn (shift)

/-- Integration of the raw signed bank stresses before taking either class combination. -/
def bankIntegral (i j : ℕ) : ℂ := ∑ b ∈ range 36, edgeMean (stressFields i j b 0).value

private theorem phased (s i j m n : ℕ) (p : Bool) :
    edgeMean (Column.Trial.stress s i j (n+m) p).value =
      signedPhase true n * edgeMean (Column.Trial.stress s i j m p).value := by
  have e : (Column.Trial.stress s i j (n+m) p).value =
      fun y => signedPhase true n * (Column.Trial.stress s i j m p).value y := by
    funext y
    have u : signedPhase p (n+m) = signedPhase true n * signedPhase p m := by
      cases p <;> simp [signedPhase,pow_add]
    simp only [StressFields.value,Column.Trial.stress,u]
    ring
  rw [e,edgeMean,edgeMean,intervalIntegral.integral_const_mul]
  ring

private theorem bankTransport (i j k b : ℕ) (hi : i < 8) (hj : j < 8) :
    edgeMean (stressFields i j b (k+1)).value =
      shift (class8[k]?.getD default)
        (fun l r => edgeMean (stressFields l r b 0).value) i j := by
  simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,if_pos (And.intro hi hj),
    stressFields,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false,
    Nat.add_sub_cancel,if_true,zero_add]
  exact phased _ _ _ _ _ _

theorem bankSum (b : Bool) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    fixedClassModel.exactMatrix b i j = bankIntegral i j + classFactor b *
      ∑ k ∈ range 42, shift (class8[k]?.getD default) bankIntegral i j := by
  change classSum b (fun m g => edgeMean (stressFields i j m g).value) = _
  rw [classSum,sum_add_distrib,← mul_sum,sum_comm]
  congr 2
  apply sum_congr rfl
  intro k _
  simp only [bankTransport i j k _ hi hj,shift,LinearMap.coe_mk,AddHom.coe_mk,
    if_pos (And.intro hi hj),bankIntegral,mul_sum]

#print axioms bankSum
end
end Klein.Stability
