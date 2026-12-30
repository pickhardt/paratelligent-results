import WRegular
import WColumn

/-! # Assembling the regular eigenfields

Each of the sixteen real coordinates belongs to the same scalar
eigenspace. Taking its derivative commutes with projection from the
column at every chamber point, including its boundary. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {d : Domain H μ ν} {g : ℝ}
open Hurwitz DeckFrame _root_.Metric

namespace ScalarRead
variable (a : ScalarRead d)

theorem elliptic [CompleteSpace H] (b : ScalarBasis d g) (mr : Measurable d.pole.r)
    (unit : ∃ c, ∀ x, a.value (b.mode 0) x = c)
    (h : ∀ i, b.scalar.eigen i = g → a.Regular (b.mode i)) :
    (a.column b mr unit).Elliptic := by
  intro z hz e
  have k (i : Fin 16) := a.regular_span b h (z i) ((global_iff d mr z).mp hz i)
    (show d.lap (z i) = g • d.u (z i) from congrArg (fun y : ColumnSpace H => y i) e)
  unfold Regular at k
  choose f diff inv val axis using k
  let v : ℂ → Vec := fun w => assemble fun i => f i w
  have c : ContDiffOn ℝ 1 v (ball (0:ℂ) 1) := assemble_contDiffOn diff
  refine ⟨v,c,?_,?_,?_⟩
  · intro y t hy ht h
    exact congrArg assemble (funext fun i => inv i y t hy ht h)
  · intro x
    exact congrArg assemble (funext fun i => val i x)
  · intro x j
    have u := place_in x.1 x.2.property.1
    have dv : DifferentiableAt ℝ v (place x.1 x.2.val) :=
      (c.differentiableOn le_rfl).differentiableAt
        (isOpen_ball.mem_nhds (by simpa [mem_ball] using u))
    have d' : DifferentiableAt ℝ (v ∘ place x.1) x.2.val :=
      dv.comp _ (place_diff _ x.2.property.1)
    apply assemble_ext
    intro i
    have ei : takeCoord i ∘ (v ∘ place x.1) = f i ∘ place x.1 :=
      funext fun _ => take_assemble i _
    change takeCoord i (if j then joinFields a.dy z x else joinFields a.dx z x) = _
    rw [take_gradient_at i d',ei,←axis i x j]
    split <;> exact take_join _ _ _ _

#print axioms elliptic
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard

