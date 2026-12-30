import JGIntegral

/-! # Constructing the change of symplectic coordinates

A family of oriented loops has the same intersection data in two
coordinate systems. Six of the images are the elementary vectors.
This determines the coordinate change over the integers. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


structure Related where
  idx : Type
  u : idx → Coordinates
  v : idx → Coordinates
  pair : ∀ i j, form (u i) (u j) = form (v i) (v j)
  probe : Fin 6 → idx
  axes : ∀ i, v (probe i) = axis i

namespace Related
variable (a : Related)

def read (z : Fin 6 → Coordinates) (x : Coordinates) : Coordinates :=
  ![form x (z 3),form x (z 4),form x (z 5),form (z 0) x,form (z 1) x,form (z 2) x]

def change : Coordinates →+ Coordinates where
  toFun x := read (a.u ∘ a.probe) x
  map_zero' := by funext i;fin_cases i <;> simp [read]
  map_add' := by intros;funext i;fin_cases i <;> simp [read]

theorem acts (i : a.idx) : a.change (a.u i) = a.v i := by
  change read _ _ = _
  simp only [read,Function.comp_apply,a.pair,a.axes]
  change ![intersection _ _,intersection _ _,intersection _ _,
    intersection _ _,intersection _ _,intersection _ _] = _
  funext k
  fin_cases k <;> simp [axis,intersection]

def write (x : Coordinates) :=
  x 0 • a.u (a.probe 0) + x 1 • a.u (a.probe 1) + x 2 • a.u (a.probe 2) +
  x 3 • a.u (a.probe 3) + x 4 • a.u (a.probe 4) + x 5 • a.u (a.probe 5)

theorem inverse (x : Coordinates) : a.change (a.write x) = x := by
  simp only [write,map_add,map_zsmul,a.acts,a.axes]
  funext i
  fin_cases i <;> simp [axis]

theorem onto : Function.Surjective a.change := fun x => ⟨_,a.inverse x⟩

theorem backwards (x : Coordinates) : a.write (a.change x) = x := by
  have inj : Function.Injective a.change :=
    IsNoetherian.injective_of_surjective_endomorphism a.change.toIntLinearMap a.onto
  exact inj (a.inverse _)

theorem preserves (x y : Coordinates) : form (a.change x) (a.change y) = intersection x y := by
  have h (i : a.idx) : form (a.change (a.u i)) (a.change y) = form (a.u i) y := by
    rw [← a.backwards y]
    simp only [write,map_add,map_zsmul,a.acts,a.pair]
  change _ = form x y
  rw [← a.backwards x]
  simp only [write,map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,h]

#print axioms preserves
end Related

end
end Klein.Pants.Weave

