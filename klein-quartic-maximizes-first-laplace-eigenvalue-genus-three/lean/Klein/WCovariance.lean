import WColumn

/-! Moving the faces of a scalar section gives the required covariance
of every real-linear transformation of the sixteen-component field.
Linearity of both boundary constraints keeps each row global. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : Domain H μ ν} {g : ℝ}

namespace ScalarRead
variable (a : ScalarRead d)

def Natural : Prop := ∀ k z, d.calculus.global z →
  ∃ w, d.calculus.global w ∧ (∀ x, a.value w (moveFace k x) = a.value z x) ∧
    (∀ᵐ x ∂μ, a.repr (d.lap w) (moveFace k x) = a.repr (d.lap z) x)

def entry (L : Vec →L[ℝ] Vec) (i j : Fin 16) : ℝ := takeCoord i (L (frame j))

theorem entry_sum (L : Vec →L[ℝ] Vec) (i : Fin 16) (v : Vec) :
    (∑ j, entry L i j * takeCoord j v) = takeCoord i (L v) := by
  have e : ∑ j, takeCoord j v • frame j = v := frame.sum_repr v
  have m := congrArg (fun u => takeCoord i (L u)) e
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm,entry] using m

def mix (L : Vec →L[ℝ] Vec) (w : Fin 16 → H) : ColumnSpace H :=
  (WithLp.equiv 2 _).symm fun i => ∑ j, entry L i j • w j

theorem mix_global (L : Vec →L[ℝ] Vec) (mr : Measurable d.pole.r)
    (w : Fin 16 → H) (hw : ∀ j, d.calculus.global (w j)) :
    (columns d mr).calculus.global (mix L w) := by
  rw [global_iff]
  intro i
  change d.calculus.global (∑ j, entry L i j • w j)
  simp only [Calculus.global,map_sum,map_smul,fun j => (hw j).1,fun j => (hw j).2,
    smul_zero,Finset.sum_const_zero,and_self]

theorem mix_apply (L : Vec →L[ℝ] Vec) (w : Fin 16 → H) (f : H →ₗ[ℝ] Faces → ℝ)
    (v : Vec) (x : Faces) (hv : ∀ j, f (w j) x = takeCoord j v) :
    joinFields f (mix L w) x = L v := by
  apply assemble_ext
  intro i
  rw [take_join,← entry_sum]
  change f (∑ j, entry L i j • w j) x = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv]

variable [CompleteSpace H]

theorem covariance (b : ScalarBasis d g) (mr : Measurable d.pole.r)
    (unit : ∃ c, ∀ x, a.value (b.mode 0) x = c) (h : a.Natural) :
    (a.column b mr unit).Covariance := by
  intro k L z hz
  have t := (global_iff d mr z).mp hz
  choose w hw ev lap using fun j => h k (z j) (t j)
  refine ⟨mix L w,mix_global L mr w hw,?_,?_⟩
  · intro x
    change joinFields a.value (mix L w) (moveFace k x) = L (joinFields a.value z x)
    apply mix_apply
    intro j
    rw [ev,take_join]
  · filter_upwards [ae_all_iff.mpr lap] with x hx
    change joinFields (a.repr.comp d.lap) (mix L w) (moveFace k x) =
      L (joinFields (a.repr.comp d.lap) z x)
    apply mix_apply
    intro j
    rw [take_join]
    exact hx j

#print axioms entry_sum
#print axioms mix_global
#print axioms covariance
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard
