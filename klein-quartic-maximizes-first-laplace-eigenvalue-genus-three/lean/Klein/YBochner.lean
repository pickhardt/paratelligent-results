import YJet

/-! # Closing the space of vector jets
An integrated scalar equality on the test subspace suffices.
First extend it by continuity and then polarize on the closure. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

namespace WeakJet

def BochnerOn (G : Submodule ℝ Space) : Prop :=
  ∀ v ∈ G, ⟪v,v⟫ = ⟪div v,div v⟫ + ⟪curl v,curl v⟫ +
    2 * (⟪X v,X v⟫ + ⟪Y v,Y v⟫)

variable {G : Submodule ℝ Space}

theorem BochnerOn.extend (h : BochnerOn G) : BochnerOn G.topologicalClosure := by
  have cl : IsClosed {v : Space | ⟪v,v⟫ = ⟪div v,div v⟫ + ⟪curl v,curl v⟫ +
      2 * (⟪X v,X v⟫ + ⟪Y v,Y v⟫)} := isClosed_eq (by fun_prop) (by fun_prop)
  exact fun _ hv => closure_minimal (s := (G : Set Space)) (fun v h' => h v h') cl hv

theorem BochnerOn.bilinear (h : BochnerOn G) (v w : G.topologicalClosure) :
    ⟪v,w⟫ = ⟪div v,div w⟫ + ⟪curl v,curl w⟫ +
      2 * (⟪X v,X w⟫ + ⟪Y v,Y w⟫) := by
  have q := h.extend (v.val+w.val) (G.topologicalClosure.add_mem v.property w.property)
  simp only [map_add,inner_add_left,inner_add_right] at q
  rw [real_inner_comm v.val w.val,real_inner_comm (div v.val) (div w.val),
    real_inner_comm (curl v.val) (curl w.val),real_inner_comm (X v.val) (X w.val),
    real_inner_comm (Y v.val) (Y w.val)] at q
  change ⟪v.val,w.val⟫ = _
  linarith only [h.extend v.val v.property,h.extend w.val w.property,q]

theorem adjoint_limit (w : Space) (b : Bulk)
    (h : ∀ v ∈ G, ⟪X v,X w⟫ + ⟪Y v,Y w⟫ = -⟪div v,b⟫)
    (v : G.topologicalClosure) : ⟪X v,X w⟫ + ⟪Y v,Y w⟫ = -⟪div v,b⟫ := by
  have cl : IsClosed {z : Space | ⟪X z,X w⟫ + ⟪Y z,Y w⟫ = -⟪div z,b⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (s := (G : Set Space)) (fun z hz => h z hz) cl v.property

#print axioms BochnerOn.bilinear
end WeakJet
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
