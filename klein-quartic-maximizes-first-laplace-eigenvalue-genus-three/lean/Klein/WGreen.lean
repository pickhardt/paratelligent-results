import WProjections
import WWeight

/-! The three scalar integration identities. Each term is continuous
in the product of the L² norms, including the two boundary traces. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000


def Green (z w : Raw) : Prop :=
  ⟪grad false z,grad false w⟫ + ⟪grad true z,grad true w⟫ =
  ⟪delta z,valL w⟫ + ⟪bank false true z,bank false false w⟫ -
    ⟪bank true true z,bank true false w⟫

def edgeForm (p q : EdgeL) : ℝ := ⟪p,Dmul p⟫ + ⟪q,Dmul q⟫

def FieldFlux (z : Raw) : Prop :=
  edgeForm (bank false false z) (bank true false z) =
    ⟪valL z,Cmul (valL z)⟫ +
      2*(⟪grad false z,Xmul (valL z)⟫ + ⟪grad true z,Ymul (valL z)⟫)

def GradFlux (z : Raw) : Prop :=
  edgeForm (bank false true z) (bank true true z) + edgeForm (tanL false z) (tanL true z) =
    (⟪grad false z,Cmul (grad false z)⟫ + ⟪grad true z,Cmul (grad true z)⟫) +
      2*((⟪hes false false z,Xmul (grad false z)⟫ + ⟪hes false true z,Ymul (grad false z)⟫) +
         (⟪hes true false z,Xmul (grad true z)⟫ + ⟪hes true true z,Ymul (grad true z)⟫))

structure SmoothLaws : Prop where
  parts : ∀ z ∈ core, ∀ w ∈ core, Green z w
  field : ∀ z ∈ core, FieldFlux z
  gradient : ∀ z ∈ core, GradFlux z

structure Laws : Prop where
  parts : ∀ z w : D, Green z.val w.val
  field : ∀ z : D, FieldFlux z.val
  gradient : ∀ z : D, GradFlux z.val

theorem field_closed : IsClosed {z | FieldFlux z} := by
  unfold FieldFlux edgeForm
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem grad_closed : IsClosed {z | GradFlux z} := by
  unfold GradFlux edgeForm
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem green_closed (z : Raw) : IsClosed {w | Green z w} ∧ IsClosed {w | Green w z} := by
  unfold Green
  constructor <;> exact isClosed_eq (by fun_prop) (by fun_prop)

theorem SmoothLaws.extend (a : SmoothLaws) (density : closure core = (D : Set Raw)) :
    Laws := by
  have h (z : D) : z.val ∈ closure core := by rw [density]; exact z.property
  constructor
  · intro z w
    have l : core ⊆ {x | Green x w.val} := by
      intro x hx
      exact closure_minimal (show core ⊆ {y | Green x y} from fun y => a.parts x hx y)
        (green_closed x).1 (h w)
    exact closure_minimal l (green_closed w.val).2 (h z)
  · exact fun z => closure_minimal (fun x => a.field x) field_closed (h z)
  · exact fun z => closure_minimal (fun x => a.gradient x) grad_closed (h z)

#print axioms SmoothLaws.extend
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
