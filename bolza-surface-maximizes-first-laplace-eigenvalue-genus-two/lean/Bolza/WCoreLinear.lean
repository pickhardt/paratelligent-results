import WCoreFinite
import WNormRotate
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # The full test domain

Take the image of all admissible weight-one chart systems in L². A
complex-linear section of this surjection chooses representatives
simultaneously and preserves rotation by a quarter turn. -/
namespace Bolza.Poincare.Center
open Tube Complex Metric MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {p : X → ℂ → X}
    (c : Tube.Centered p)

def forms : Submodule ℂ (X → ℂ → ℂ) where
  carrier := {F | Test c F}
  zero_mem' := by
    refine ⟨fun _ => contDiffAt_const,fun x => ?_,?_⟩
    · exact Eventually.of_forall fun z => Eventually.of_forall fun w => by simp
    · exact measurable_const
  add_mem' {F G} h k := by
    change Test c F at h
    change Test c G at k
    refine ⟨fun x => (h.smooth x).add (k.smooth x),fun x => ?_,?_⟩
    · filter_upwards [h.compatible x,k.compatible x] with z a b
      filter_upwards [a,b] with w l r
      rw [Pi.add_apply,Pi.add_apply,l,r,Pi.add_apply,Pi.add_apply,mul_add]
    · exact h.joint.add k.joint
  smul_mem' r F h := by
    change Test c F at h
    refine ⟨fun x => contDiffAt_const.mul (h.smooth x),fun x => ?_,?_⟩
    · filter_upwards [h.compatible x] with z a
      filter_upwards [a] with w l
      rw [Pi.smul_apply,Pi.smul_apply,l,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,mul_left_comm]
    · exact h.joint.const_mul r

variable [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

def centerValue (F : forms c) :=
  (show Test c F.val from F.property).center_mem μ |>.toLp _

theorem centerValue_ae (F : forms c) :
    (centerValue c μ F : X → ℂ) =ᵐ[μ] fun x => F.val x 0 / 2 :=
  ((show Test c F.val from F.property).center_mem μ).coeFn_toLp

def evaluate : forms c →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := centerValue c μ
  map_add' F G := by
    apply Lp.ext
    filter_upwards [centerValue_ae c μ (F+G),centerValue_ae c μ F,centerValue_ae c μ G,
      Lp.coeFn_add (centerValue c μ F) (centerValue c μ G)] with x h k l e
    rw [h,e,Pi.add_apply,k,l,Submodule.coe_add,Pi.add_apply,Pi.add_apply,add_div]
  map_smul' r F := by
    apply Lp.ext
    filter_upwards [centerValue_ae c μ (r • F),centerValue_ae c μ F,
      Lp.coeFn_smul r (centerValue c μ F)] with x h k e
    rw [RingHom.id_apply,h,e,Pi.smul_apply,k,Submodule.coe_smul,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_div_assoc]

abbrev domain := LinearMap.range (evaluate c μ)

def lift : domain c μ →ₗ[ℂ] forms c :=
  ((evaluate c μ).rangeRestrict.exists_rightInverse_of_surjective
    (evaluate c μ).range_rangeRestrict).choose

theorem eval_lift (t : domain c μ) : evaluate c μ (lift c μ t) = t.val :=
  congrArg Subtype.val (LinearMap.congr_fun
    ((evaluate c μ).rangeRestrict.exists_rightInverse_of_surjective
    (evaluate c μ).range_rangeRestrict).choose_spec t)

def canonical : Tests c μ where
  tests := (domain c μ).restrictScalars ℝ
  chart := ((forms c).subtype.comp (lift c μ)).restrictScalars ℝ
  center t := by
    have e := centerValue_ae c μ (lift c μ t)
    have k : centerValue c μ (lift c μ t) = t.val := eval_lift c μ t
    rw [k] at e
    filter_upwards [e] with x h
    change (lift c μ t).val x 0 = _
    rw [h]
    ring
  smooth t := (show Test c (lift c μ t).val from (lift c μ t).property).smooth
  compatible t := (show Test c (lift c μ t).val from (lift c μ t).property).compatible
  finite_quad t := (show Test c (lift c μ t).val from (lift c μ t).property).quad_mem μ
  finite_scalar t := (show Test c (lift c μ t).val from (lift c μ t).property).scalar_mem μ

theorem rotates (s : Stokes c μ) : ((canonical c μ).core s).diskTests.Rotates := by
  intro t
  let v : domain c μ := t
  refine ⟨(-I) • v,Eventually.of_forall fun x => ?_⟩
  change (lift c μ ((-I) • v)).val x = fun z => -I * (lift c μ v).val x z
  rw [map_smul,Submodule.coe_smul,Pi.smul_apply]
  rfl

#print axioms canonical
#print axioms rotates
end
end Bolza.Poincare.Center
