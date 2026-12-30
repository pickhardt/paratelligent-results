import WColumn
import WJets

/-! Smooth data on the closed triangles are scalar. Projections onto real
coordinates commute with all derivatives, including the signed normal. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : Domain H μ ν} {g : ℝ}
abbrev RealField := Face → ℂ → ℝ
def reverse (b : Bool) (u : ℝ) := if b then -u else u

namespace ScalarRead
variable (a : ScalarRead d)
structure Realizes (P : RealField) (z : H) : Prop where
  value : ∀ x : Faces, a.value z x = P x.1 x.2.val
  first : ∀ x : Faces, ∀ i : Bool, (if i then a.dy z x else a.dx z x) =
    rgradient (P x.1) x.2.val i
  second : ∀ᵐ x ∂μ, ∀ i j, a.hess z x i j = rhessianAt (P x.1) x.2.val i j
  left : ∀ b : Bool, ∀ᵐ p ∂ν, a.read (if b then d.nl z else d.left z) p =
    rtraceAt (P (segments.face p)) (segments.wall p) b (segments.y p)
  right : ∀ b : Bool, ∀ᵐ p ∂ν, a.read (if b then d.nr z else d.right z) p =
    reverse b (rtraceAt (P (reflect false (segments.wall p) (segments.face p)))
      (segments.wall p) b (segments.y p))

def ScalarSmooth : Prop := ∀ P : RealField, (∀ i, ContDiff ℝ 2 (P i)) → ∃ z, a.Realizes P z

variable [CompleteSpace H]
theorem smooth (b : ScalarBasis d g) (mr : Measurable d.pole.r)
    (unit : ∃ c, ∀ x, a.value (b.mode 0) x = c) (h : a.ScalarSmooth) :
    (a.column b mr unit).SmoothFields := by
  intro P hp
  choose z r using fun j => h (fun i => takeCoord j ∘ P i)
    (fun i => (takeCoord j).contDiff.comp (hp i))
  let f : ColumnSpace H := (WithLp.equiv 2 _).symm z
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro x
    apply assemble_ext
    intro j
    exact (take_join a.value f x j).trans ((r j).value x)
  · intro x i
    apply assemble_ext
    intro j
    rw [take_gradient j (hp x.1)]
    cases i
    · exact (take_join a.dx f x j).trans ((r j).first x false)
    · exact (take_join a.dy f x j).trans ((r j).first x true)
  · filter_upwards [ae_all_iff.mpr (fun j => (r j).second)] with x hx
    intro i k
    apply assemble_ext
    intro j
    rw [take_hessian j (hp x.1)]
    exact (take_assemble j (fun l => a.hess (z l) x i k)).trans (hx j i k)
  · intro c
    filter_upwards [ae_all_iff.mpr (fun j => (r j).left c)] with p hp'
    apply assemble_ext
    intro j
    rw [take_trace j (hp _)]
    cases c
    · exact (take_join a.read (across d.left f) p j).trans (hp' j)
    · exact (take_join a.read (across d.nl f) p j).trans (hp' j)
  · intro c
    filter_upwards [ae_all_iff.mpr (fun j => (r j).right c)] with p hp'
    apply assemble_ext
    intro j
    cases c
    · rw [show ∀ v, turnBack false v = v from fun _ => rfl,take_trace j (hp _)]
      exact (take_join a.read (across d.right f) p j).trans (hp' j)
    · rw [show ∀ v, turnBack true v = -v from fun _ => rfl,map_neg,take_trace j (hp _)]
      exact (take_join a.read (across d.nr f) p j).trans (hp' j)

#print axioms smooth
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard
