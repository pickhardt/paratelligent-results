import MLocalArcs

/-! # Continuous geodesic lifts and changes of sheet

The lifted path uses a single frame at time zero. Its continuity is
independent of the pointwise choices of local sections along the path. -/
namespace Klein.Pants.Weave.Paving.Joint
open Primitive Primitive.Lifted
noncomputable section
set_option Elab.async false
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D}

abbrev Sky := {p : Space // upper p}

def line (a : Anchored D) (i : ℕ) (r : ℝ) : Sky :=
  ⟨a.coding.lifted i r, a.coding.plane i r⟩

def move (J : Frames a) (g : D.Γ) (p : Sky) : Sky :=
  ⟨(J.T g).L p.val, ((J.T g).time p.val).mpr p.property⟩

theorem lifted_cont (J : Frames a) (i : ℕ) : Continuous (a.coding.lifted i) := by
  change Continuous (fun r => a.frame (C.path i 0) (ray r (C.tangent i 0)))
  simp_rw [← J.frame]
  apply (J.F _).L.continuous.comp
  unfold ray
  fun_prop

theorem line_cont (J : Frames a) (i : ℕ) : Continuous (line a i) :=
  (lifted_cont J i).subtype_mk (a.coding.plane i)

theorem move_cont (J : Frames a) (g : D.Γ) : Continuous (move J g) :=
  ((J.T g).L.continuous.comp continuous_subtype_val).subtype_mk
    (fun p => ((J.T g).time p.val).mpr p.property)

#print axioms line_cont
#print axioms move_cont
end
end Klein.Pants.Weave.Paving.Joint
