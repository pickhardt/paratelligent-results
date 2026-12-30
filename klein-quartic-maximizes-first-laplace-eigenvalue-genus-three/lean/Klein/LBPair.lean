import LBStep
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
/-! # One entry per edge in the paired boundary -/
namespace Klein.Stability.Tiles.Atlas
open Klein.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

abbrev Bright := {i : Face // (rep i).sign = true}
abbrev Dark := {i : Face // (rep i).sign ≠ true}
abbrev Bank := Wall × Bright

def opposite (s : Wall) : Bright ≃ Dark where
  toFun i := ⟨reflect false s i.val,by rw [sign,i.property];decide⟩
  invFun i := ⟨reflect false s i.val,by rw [sign];simp [i.property]⟩
  left_inv i := Subtype.ext (reflect_twice _ _ _)
  right_inv i := Subtype.ext (reflect_twice _ _ _)

theorem size : Fintype.card Bright = 168 := by
  have a := Fintype.card_congr (opposite 0)
  have b := Fintype.card_subtype_compl (fun i : Face => (rep i).sign = true)
  change Fintype.card Dark = Fintype.card Face - Fintype.card Bright at b
  rw [show Fintype.card Face = 336 from Fintype.card_fin _] at b
  omega

theorem count : Fintype.card Bank = 504 := by
  rw [Fintype.card_prod,size,Fintype.card_fin]

def number : Fin 504 ≃ Bank :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,count])

#print axioms count

end
end Klein.Stability.Tiles.Atlas

