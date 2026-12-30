import MSquare

/-! # Local sheets of a free quotient

Let the projection be continuous, open and locally injective. Choose an
open set on which it is injective. Each point above its image is obtained
from the local inverse by a unique group element. This sheet label is
locally constant on the preimage, giving a covering trivialization. -/
namespace Klein.RelativeLift
open Set Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem covering {U V G : Type} [TopologicalSpace U] [TopologicalSpace V] [Group G]
    {π : U → V} (move : G → U → U) (cont : ∀ g, Continuous (move g))
    (one : ∀ x, move 1 x = x) (mul : ∀ g h x, move (g*h) x = move g (move h x))
    (over : ∀ g x, π (move g x) = π x)
    (free : ∀ x, Function.Injective (fun g => move g x))
    (orbit : ∀ {x y}, π x = π y → ∃ g, move g x = y)
    (surj : Function.Surjective π) (pc : Continuous π) (po : IsOpenMap π)
    (inj : ∀ x, ∃ s : Set U, IsOpen s ∧ x ∈ s ∧ s.InjOn π) : IsCoveringMap π := by
  classical
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := discreteTopology_bot G
  intro y
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨s,hs,hx,hi⟩ := inj x
  letI : Nonempty U := ⟨x⟩
  let e := PartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv π s) pc.continuousOn po hs
  let sec : V → U := e.symm
  have section_eq (z : V) (hz : z ∈ π '' s) : π (sec z) = z := e.right_inv hz
  have inverse_eq (u : U) (hu : u ∈ s) : sec (π u) = u := e.left_inv hu
  have exist (u : U) : ∃ g, π u ∈ π '' s → move g (sec (π u)) = u := by
    by_cases h : π u ∈ π '' s
    · obtain ⟨g,hg⟩ := orbit (section_eq (π u) h)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose sheet sheet_eq using exist
  have label (g : G) (u : U) (hu : u ∈ s) : sheet (move g u) = g := by
    have h := sheet_eq (move g u) (by rw [over]; exact mem_image_of_mem π hu)
    rw [over, inverse_eq u hu] at h
    exact free u h
  have local_label : ContinuousOn sheet (π ⁻¹' (π '' s)) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    let g := sheet u
    have base : move g⁻¹ u ∈ s := by
      have eq : move g (sec (π u)) = u := sheet_eq u hu
      rw [← eq, ← mul, inv_mul_cancel, one]
      exact e.map_target hu
    apply (continuousAt_const (y := g)).congr_of_eventuallyEq
    filter_upwards [(hs.preimage (cont g⁻¹)).mem_nhds base] with v hv
    have h := label g (move g⁻¹ v) hv
    rw [← mul,mul_inv_cancel,one] at h
    exact h
  have base_open := po s hs
  let chart : Trivialization G π :=
    { toFun := fun u => (π u, sheet u)
      invFun := fun z => move z.2 (sec z.1)
      source := π ⁻¹' (π '' s)
      target := (π '' s) ×ˢ univ
      map_source' := fun _ h => ⟨h,mem_univ _⟩
      map_target' := by
        intro z hz
        change π (move z.2 (sec z.1)) ∈ π '' s
        rw [over,section_eq _ hz.1]
        exact hz.1
      left_inv' := fun u hu => sheet_eq u hu
      right_inv' := by
        intro z hz
        exact Prod.ext ((over _ _).trans (section_eq _ hz.1)) (label _ _ (e.map_target hz.1))
      open_source := base_open.preimage pc
      open_target := base_open.prod isOpen_univ
      continuousOn_toFun := pc.continuousOn.prodMk local_label
      continuousOn_invFun := by
        apply continuousOn_prod_of_discrete_right.mpr
        intro g
        exact ((cont g).comp_continuousOn e.continuousOn_invFun).mono (fun _ h => h.1)
      baseSet := π '' s
      open_baseSet := base_open
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := G)
    ⟨inferInstance,chart,mem_image_of_mem π hx⟩

#print axioms covering
end
end Klein.RelativeLift
