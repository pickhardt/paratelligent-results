import IMotionOpen

/-! Separation and countability of the glued family.

Any two points in one chart inherit disjoint neighborhoods from that
chart. The only pairs left are over the origin in each of the two
coordinate planes. The open unit disks separate these because their
overlap would require two reciprocal coordinates of norm less than one.
For second countability the two charts give an open quotient map. -/
namespace Bolza.Geo.WideFamily
open PC.Wide PC.Wide.Parameters TwoCharts Set Filter Topology
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 10000
set_option Elab.async false

section Separation
variable {a : Parameters} {T : Type} [TopologicalSpace T]
    (c : a.Cover (fun z : WDisk => (z:ℂ)) T)
    (aff : OpenChart a.poly c.affine)
    (inf : OpenChart a.reciprocalFamily c.infinity)
    (overlap : ∀ u ∈ points WDisk a.poly, ∀ v ∈ points WDisk a.reciprocalFamily,
      c.affine u = c.infinity v → u.2.1 ≠ 0 ∧ v.2.1 ≠ 0)

include aff inf in
theorem coverCountable : SecondCountableTopology T := by
  let f := fun u : points WDisk a.poly => c.affine u
  let g := fun u : points WDisk a.reciprocalFamily => c.infinity u
  have hc : Continuous (Sum.elim f g) := aff.continuous.sumElim inf.continuous
  have ho : IsOpenMap (Sum.elim f g) := aff.isOpenMap.sumElim inf.isOpenMap
  have hs : Function.Surjective (Sum.elim f g) := by
    intro t
    rcases c.cover t with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr ⟨y,hy⟩,rfl⟩
  exact (ho.isQuotientMap hc hs).secondCountableTopology ho

private theorem sameChart {p : Equation} {A : Point WDisk → T}
    (o : OpenChart p A) {x y : Point WDisk}
    (hx : x ∈ points WDisk p) (hy : y ∈ points WDisk p) (h : A x ≠ A y) :
    Disjoint (𝓝 (A x)) (𝓝 (A y)) := by
  let u : points WDisk p := ⟨x,hx⟩
  let v : points WDisk p := ⟨y,hy⟩
  have ne : u ≠ v := fun e => h (congrArg (fun z => A z.val) e)
  have sep := (Filter.disjoint_map o.injective).mpr (disjoint_nhds_nhds.mpr ne)
  rw [o.map_nhds_eq,o.map_nhds_eq] at sep
  exact sep

private def core {p : Equation} (A : Point WDisk → T) : Set T :=
  (fun x : points WDisk p => A x) '' {x | ‖x.val.2.1‖ < 1}

private theorem core_mem {p : Equation} {A : Point WDisk → T} (o : OpenChart p A)
    {x : Point WDisk} (hx : x ∈ points WDisk p) (hz : x.2.1 = 0) :
    core (p := p) A ∈ 𝓝 (A x) := by
  have hc : Continuous (fun z : points WDisk p => ‖z.val.2.1‖) :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).norm
  have hi := isOpen_lt hc (continuous_const (y := (1:ℝ)))
  exact (o.isOpenMap _ hi).mem_nhds ⟨⟨x,hx⟩,by simpa using
    (show ‖x.2.1‖ < 1 by simp [hz]),rfl⟩

include inf overlap in
private theorem core_disjoint :
    Disjoint (core (p := a.poly) c.affine) (core (p := a.reciprocalFamily) c.infinity) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  have nz := (overlap u.val u.property v.val v.property e.symm).1
  have hm : change u.val ∈ points WDisk a.reciprocalFamily :=
    a.to_reciprocal u.val.1 _ _ nz u.property
  have he : (⟨change u.val,hm⟩ : points WDisk a.reciprocalFamily) = v :=
    inf.injective ((c.glue u.val.1 _ _ nz u.property).symm.trans e.symm)
  have h : ‖v.val.2.1‖ < 1 := hv
  rw [← he] at h
  change ‖u.val.2.1⁻¹‖ < 1 at h
  rw [norm_inv] at h
  exact not_lt_of_ge h.le ((one_lt_inv₀ (norm_pos_iff.mpr nz)).mpr hu)

include aff inf overlap in
private theorem acrossCharts {x y : Point WDisk}
    (hx : x ∈ points WDisk a.poly) (hy : y ∈ points WDisk a.reciprocalFamily)
    (h : c.affine x ≠ c.infinity y) : Disjoint (𝓝 (c.affine x)) (𝓝 (c.infinity y)) := by
  by_cases ex : x.2.1 = 0
  · by_cases ey : y.2.1 = 0
    · exact Filter.disjoint_iff.mpr ⟨_,core_mem aff hx ex,_,core_mem inf hy ey,
        core_disjoint c inf overlap⟩
    · have eq := c.glue_reverse y.1 _ _ ey hy
      rw [eq] at h ⊢
      exact sameChart aff hx (a.from_reciprocal _ _ _ ey hy) h
  · have eq := c.glue x.1 _ _ ex hx
    rw [eq] at h ⊢
    exact sameChart inf (a.to_reciprocal _ _ _ ex hx) hy h

include aff inf overlap in
theorem coverHausdorff : T2Space T := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y ne
  rcases c.cover x with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;>
    rcases c.cover y with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
  · exact sameChart aff hu hv ne
  · exact acrossCharts c aff inf overlap hu hv ne
  · exact (acrossCharts c aff inf overlap hv hu ne.symm).symm
  · exact sameChart inf hu hv ne

end Separation

variable (a : Parameters)

instance hausdorff : T2Space (Total a) :=
  coverHausdorff (cover a) (first_open a) (second_open a) (overlap a)

instance countable : SecondCountableTopology (Total a) :=
  coverCountable (cover a) (first_open a) (second_open a)

theorem proper : IsProperMap (proj a) := by
  letI : LocallyCompactSpace WDisk := (show IsOpen WDisk from Metric.isOpen_ball).locallyCompactSpace
  exact (cover a).proper continuous_subtype_val

theorem compact_fiber (z : WDisk) : IsCompact (proj a ⁻¹' {z}) :=
  (cover a).compact_preimage continuous_subtype_val isCompact_singleton

#print axioms proper
#print axioms hausdorff
#print axioms countable
end
end Bolza.Geo.WideFamily
