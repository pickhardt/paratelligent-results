import BLocalQuotient

/-! # Local connectedness descends to the surface
A component in an open set pulls back to a union of open
components of the inverse image. The compact-cover argument for
the quotient topology suffices without choosing local inverses. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Set Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

theorem local_quotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] {f : X → Y} (q : IsQuotientMap f) :
    LocallyConnectedSpace Y := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U o y _
  apply q.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change f x ∈ connectedComponentIn U y at hx
  have h : x ∈ f ⁻¹' U := connectedComponentIn_subset U y hx
  have sub : connectedComponentIn (f ⁻¹' U) x ⊆ f ⁻¹' connectedComponentIn U y := by
    rw [connectedComponentIn_eq hx]
    intro z hz
    exact connectedComponentIn_mono (f x) (image_preimage_subset f U)
      (q.continuous.mapsTo_connectedComponentIn h hz)
  exact Filter.mem_of_superset (connectedComponentIn_mem_nhds
    ((o.preimage q.continuous).mem_nhds h)) sub

namespace TopologyOn
theorem local_space {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} (T : TopologyOn a) {lam : ℝ} {W : Weak lam C.Point}
    {A : Spline.Area W} (b : Banks T A []) : letI := T.space; LocallyConnectedSpace C.Point := by
  letI := T.space
  exact local_quotient (T.quotient b)

#print axioms local_space
end TopologyOn
end
end Klein.Pants.Weave.Paving
