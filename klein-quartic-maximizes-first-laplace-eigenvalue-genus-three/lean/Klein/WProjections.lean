import WCore
import WCodes
import WIndex

/-! The complete list of projected components of a broken scalar jet.
The sign of the Laplacian agrees with the nonnegative spectrum. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

def core : Set Raw := {w | ∃ P : RealField, (∀ i, ContDiff ℝ 2 (P i)) ∧ HasJet P w}

def valL : Raw →L[ℝ] Bulk := ContinuousLinearMap.fst ℝ _ _
def grad (i : Bool) : Raw →L[ℝ] Bulk where
  toFun z := z.2.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def hes (i j : Bool) : Raw →L[ℝ] Bulk where
  toFun z := z.2.2.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def bank (r b : Bool) : Raw →L[ℝ] EdgeL where
  toFun z := z.2.2.2.1 r b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def tanL (r : Bool) : Raw →L[ℝ] EdgeL where
  toFun z := z.2.2.2.2 r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

def delta : Raw →L[ℝ] Bulk := -hes false false - hes true true

def Matches (z : Raw) : Prop := ∀ b, bank false b z = bank true b z

def includeL : D →ₗ[ℝ] Bulk := valL.toLinearMap.comp D.subtype
def shiftedL : D →ₗ[ℝ] Bulk := (valL+delta).toLinearMap.comp D.subtype

/-- Standard scalar graph properties used independently of the eigenbasis. -/
structure Graph : Prop where
  closed_jet : Function.Injective includeL
  solve : ∀ f : Bulk, ∃ w : D, Matches w.val ∧ shiftedL w = f
  bochner : ∀ w : D, Matches w.val →
    (‖hes false false w.val‖^2 + ‖hes false true w.val‖^2) +
    (‖hes true false w.val‖^2 + ‖hes true true w.val‖^2) =
    ‖delta w.val‖^2 + (‖grad false w.val‖^2 + ‖grad true w.val‖^2)

def Graph.index (a : Graph) : Bulk ≃ₗ[ℝ] D :=
  LinearEquiv.ofRankEq Bulk D <| le_antisymm
    (shiftedL.rank_le_of_surjective (fun f => (a.solve f).imp fun _ h => h.2))
    (includeL.rank_le_of_injective a.closed_jet)

def Graph.jet (a : Graph) : Bulk →ₗ[ℝ] Raw := D.subtype.comp a.index.toLinearMap

theorem Graph.index_eq (a : Graph) (x : D) : a.jet (a.index.symm x) = x.val :=
  congrArg Subtype.val (a.index.apply_symm_apply x)

#print axioms Graph.index
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
