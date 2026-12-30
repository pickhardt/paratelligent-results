import RealModes
import RealFunctions
import RealBasePoint

/-! The integral of the exact part is the increment of its primitive.
On closed cycles only the two holomorphic forms and their conjugates
contribute to the period vector. -/
namespace Bolza.Geo
open PC MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

def linePeriod (v : Cycle) (w : functions) (x y : Weights) : ℂ :=
  (w (Quintic.basePoint (Quintic.base.aff (v.x 1,v.y 1))) -
    w (Quintic.basePoint (Quintic.base.aff (v.x 0,v.y 0)))) +
  ∫ t in Set.Ioc (0:ℝ) 1, (x 0 * v.form 0 0 t + x 1 * v.form 1 0 t) +
    conj (y 0 * v.form 0 0 t + y 1 * v.form 1 0 t)

private theorem integrate_modes (v : Cycle) (x : Weights) :
    IntegrableOn (fun t => x 0 * v.form 0 0 t + x 1 * v.form 1 0 t) (Set.Ioc (0:ℝ) 1) ∧
    (∫ t in Set.Ioc (0:ℝ) 1, x 0 * v.form 0 0 t + x 1 * v.form 1 0 t) =
      x 0 * v.period 0 0 + x 1 * v.period 1 0 := by
  have a := Integrable.const_mul (v.form_int 0 0).1 (x 0)
  have b := Integrable.const_mul (v.form_int 1 0).1 (x 1)
  refine ⟨a.add b,?_⟩
  rw [integral_add a b, integral_const_mul, integral_const_mul]
  rfl

private theorem mode_vector {c : IntegralHomology} (b : SinglePole c)
    (x : Weights) (k : Fin 4) :
    vector b.meromorphic.data.reference x k =
      x 0 * (b.basis k).period 0 0 + x 1 * (b.basis k).period 1 0 := by
  have m (i : Fin 4) : Bilinear.rawPeriods b.basis (Bilinear.monic i.val) k =
      (b.basis k).period i.val 0 := congrFun (Bilinear.raw_monic b.basis i) k
  exact congrArg₂ (fun a d => x 0 * a + x 1 * d) (m 0) (m 1)

theorem linePeriod_eq {c : IntegralHomology} (b : SinglePole c)
    (w : functions) (x y : Weights) :
    (fun k => linePeriod (b.basis k) w x y) =
      vector b.meromorphic.data.reference x + bar (vector b.meromorphic.data.reference y) := by
  funext k
  let v := b.basis k
  have a := integrate_modes v x
  have d := integrate_modes v y
  have e : IntegrableOn (fun t => conj (y 0 * v.form 0 0 t + y 1 * v.form 1 0 t))
      (Set.Ioc (0:ℝ) 1) := Complex.conjCLE.toContinuousLinearMap.integrable_comp d.1
  rw [linePeriod,(b.basis k).closedX,(b.basis k).closedY,sub_self,zero_add,
    integral_add a.1 e,integral_conj,a.2,d.2,Pi.add_apply,bar,mode_vector,mode_vector]

#print axioms linePeriod_eq
end
end Bolza.Geo
