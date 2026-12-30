import WExpansion
import WLow
import WRead
import VRealized

/-! The vector readout and normalization of its L² norms. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : Domain H μ ν} {g : ℝ}

namespace ScalarRead
variable (a : ScalarRead d)

theorem volume (z : H) : normData μ (fun x => a.value z x ^ 2) (‖d.u z‖^2) := by
  have e : (fun x => a.repr (d.u z) x ^ 2) =ᵐ[μ] fun x => a.value z x ^ 2 := by
    filter_upwards [a.inclusion z] with x h using by rw [h]
  exact ⟨(a.isometry _).1.congr e,(integral_congr_ae e).symm.trans (a.isometry _).2⟩

def evaluation (mr : Measurable d.pole.r) : ComplexTest.Evaluation μ (columns d mr).calculus where
  val := joinFields a.value
  dx := joinFields a.dx
  dy := joinFields a.dy
  volume z := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact join_data (fun i => a.volume (z i)) (fun _ => assemble_norm _)
  energy z := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply join_data (r:=fun i => ‖d.d (z i)‖^2) (fun i => a.energy (z i))
    intro x
    change ‖assemble _‖^2 + ‖assemble _‖^2 = _
    rw [assemble_norm,assemble_norm,Finset.sum_add_distrib]
    rfl

def hessian : ColumnSpace H →ₗ[ℝ] Faces → Bool → Bool → Vec where
  toFun z x i j := assemble (fun k => a.hess (z k) x i j)
  map_add' z w := by
    funext x i j
    simp only [PiLp.add_apply,map_add,Pi.add_apply]
    exact assemble.map_add (fun k => a.hess (z k) x i j) (fun k => a.hess (w k) x i j)
  map_smul' r z := by
    funext x i j
    simp only [PiLp.smul_apply,map_smul,Pi.smul_apply,RingHom.id_apply]
    exact assemble.map_smul r (fun k => a.hess (z k) x i j)

theorem norm_second (z : ColumnSpace H) :
    normData μ (fun x => sizeSq (a.hessian z x)) (‖across d.dd z‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply join_data (r:=fun i => ‖d.dd (z i)‖^2) (fun i => a.second (z i))
  intro x
  simp only [sizeSq,hessian,LinearMap.coe_mk,AddHom.coe_mk,assemble_norm,
    tensorSq,Finset.sum_add_distrib]

variable [CompleteSpace H]

def column (b : ScalarBasis d g) (mr : Measurable d.pole.r)
    (unit : ∃ c, ∀ x, a.value (b.mode 0) x = c) :
    Space (ColumnSpace H) g where
  domain := columns d mr
  basis := b.vector mr
  eval := a.evaluation mr
  hess := a.hessian
  second := a.norm_second
  repr := joinFields a.repr
  isometry := join_norm a.isometry
  read := joinFields a.read
  edgeNorm := join_norm a.edgeNorm
  inclusion z := by
    filter_upwards [ae_all_iff.mpr (fun i => a.inclusion (z i))] with x hx
    exact congrArg assemble (funext hx)
  laplace z := by
    filter_upwards [ae_all_iff.mpr (fun i => a.laplace (z i))] with x hx
    apply assemble_ext
    intro i
    change takeCoord i (assemble (fun j => a.repr (d.lap (z j)) x)) =
      takeCoord i (-assemble _ - assemble _)
    rw [take_assemble,map_sub,map_neg,take_assemble,take_assemble]
    exact hx i
  harmonic z hz e := by
    obtain ⟨c,hc⟩ := unit
    have k (i : Fin 16) := b.constant (z i) ((global_iff d mr z).mp hz i)
      (show d.lap (z i) = 0 from congrArg (fun y : ColumnSpace H => y i) e)
    choose r hr using k
    refine ⟨assemble (fun i => r i * c),Filter.Eventually.of_forall fun x => ?_⟩
    change assemble (fun i => a.value (z i) x) = _
    simp only [hr,map_smul,Pi.smul_apply,hc,smul_eq_mul]

#print axioms evaluation
#print axioms column
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard
