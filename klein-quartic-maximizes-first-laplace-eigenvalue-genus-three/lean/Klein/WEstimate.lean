import WStore
import WDiv
import WEdgeBasis

/-! Control of the traces by interior norms, before any choice of
coordinates on the graph. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

def G2 (z : Raw) := ‖grad false z‖^2 + ‖grad true z‖^2
def H2 (z : Raw) := (‖hes false false z‖^2 + ‖hes false true z‖^2) +
  (‖hes true false z‖^2 + ‖hes true true z‖^2)
def B2 (z : Raw) (j : Bool) := ‖bank false j z‖^2 + ‖bank true j z‖^2
def T2 (z : Raw) := ‖tanL false z‖^2 + ‖tanL true z‖^2

def Bochner : Prop := ∀ w : D, Matches w.val →
  H2 w.val = ‖delta w.val‖^2 + G2 w.val

private theorem easy {u d p : Bulk} (f : Flux u d p) :
    ‖p‖^2 ≤ 600*‖u‖^2 + 200*‖d‖^2 := by
  nlinarith only [f.estimate,sq_nonneg (‖u‖-‖d‖)]

private def joined (b : HilbertBasis ℕ ℝ Bulk) (l r : EdgeL) :=
  couple b (encodeTo b edgeBasis l) (encodeTo b edgeBasis r)

private theorem joined_sq (b : HilbertBasis ℕ ℝ Bulk) (l r : EdgeL) :
    ‖joined b l r‖^2 = ‖l‖^2 + ‖r‖^2 := by
  simp only [joined,couple_norm,LinearIsometryEquiv.norm_map]

theorem field_bound (b : HilbertBasis ℕ ℝ Bulk) (a : Laws) (w : D) :
    B2 w.val false ≤ 600*‖valL w.val‖^2 + 200*G2 w.val := by
  have e := easy (scalarDiv b _ _ _ _ _ _ (joined_sq b _ _) (a.field w)).flux
  rw [joined_sq,couple_norm] at e
  exact e

theorem gradient_bound (b : HilbertBasis ℕ ℝ Bulk) (a : Laws) (w : D) :
    B2 w.val true + T2 w.val ≤ 600*G2 w.val + 200*H2 w.val := by
  have t (l r s u : EdgeL) :
      ‖couple b (joined b l r) (joined b s u)‖^2 =
      (‖l‖^2 + ‖r‖^2)+(‖s‖^2 + ‖u‖^2) := by rw [couple_norm,joined_sq,joined_sq]
  have e := easy (gradDiv b _ _ _ _ _ _ _ _ _ _ _ (t _ _ _ _) (a.gradient w)).flux
  rw [t] at e
  simp only [couple_norm] at e
  exact e

theorem energy (a : Laws) (w : D) (h : Matches w.val) :
    ‖shiftedL w‖^2 = ‖valL w.val‖^2 + 2*G2 w.val + ‖delta w.val‖^2 := by
  have e := a.parts w w
  unfold Green at e
  rw [h true,h false,add_sub_cancel_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  change ‖valL w.val + delta w.val‖^2 = _
  rw [norm_add_sq_real,real_inner_comm,← e]
  unfold G2
  ring

#print axioms gradient_bound
#print axioms energy
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
