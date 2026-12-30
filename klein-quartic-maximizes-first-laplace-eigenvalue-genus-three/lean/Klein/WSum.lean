import VSpace

/-! The common real code space for a complex eight-column. All ten
operators of the scalar graph act on the sixteen coordinates separately. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

abbrev ColumnSpace (H : Type) [NormedAddCommGroup H] := PiLp 2 (fun _ : Fin 16 => H)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def across (f : H →ₗ[ℝ] H) : ColumnSpace H →ₗ[ℝ] ColumnSpace H where
  toFun x := (WithLp.equiv 2 _).symm fun i => f (x i)
  map_add' x y := by ext i; exact f.map_add (x i) (y i)
  map_smul' r x := by ext i; exact f.map_smul r (x i)

@[simp] theorem across_apply (f : H →ₗ[ℝ] H) (x : ColumnSpace H) (i : Fin 16) :
    across f x i = f (x i) := rfl

theorem across_eq (f g : H →ₗ[ℝ] H) (x : ColumnSpace H) :
    across f x = across g x ↔ ∀ i, f (x i) = g (x i) := by
  constructor
  · exact fun e i => congrArg (fun v : ColumnSpace H => v i) e
  · intro h
    ext i
    exact h i

#print axioms across_eq
end
end Klein.Stability.Tiles.Triangulation.Standard
