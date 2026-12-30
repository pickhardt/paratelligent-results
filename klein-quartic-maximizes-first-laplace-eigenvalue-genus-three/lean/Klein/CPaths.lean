import CMCompact
/-! A distance estimate against each fixed center on a neighborhood
suffices for a global estimate when the domain has minimizing segments.
The radii of these neighborhoods may have infimum zero. -/
namespace Klein.Hexagonal
open Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {Y Z : Type} [MetricSpace Y] [MetricSpace Z]

def Segments (Y : Type) [MetricSpace Y] : Prop :=
  ∀ x y : Y, ∃ γ : ℝ → Y, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
    ∀ s t : ℝ, s ≤ t → dist (γ t) (γ s) ≤ (t - s) * dist x y

def LocallyShort (f : Y → Z) : Prop :=
  ∀ y, ∀ᶠ z in 𝓝 y, dist (f z) (f y) ≤ dist z y

theorem LocallyShort.cont {f : Y → Z} (h : LocallyShort f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp (show Tendsto (fun z : Y => z) (𝓝 x) (𝓝 x) from tendsto_id))
    (Eventually.of_forall (fun _ => dist_nonneg)) (h x)

theorem LocallyShort.bound {f : Y → Z} (h : LocallyShort f) (g : Segments Y)
    (x y : Y) : dist (f x) (f y) ≤ dist x y := by
  obtain ⟨γ,c,e,k,d⟩ := g x y
  let S := {t : ℝ | dist (f (γ t)) (f x) ≤ t * dist x y}
  have closed : IsClosed S :=
    isClosed_le ((h.cont.comp c).dist continuous_const) (continuous_id.mul continuous_const)
  have start : 0 ∈ S := by simp [S,e]
  have step (s : ℝ) (hs : s ∈ S ∩ Ico 0 1) : S ∈ 𝓝[>] s := by
    have t : ∀ᶠ u in 𝓝[>] s, dist (f (γ u)) (f (γ s)) ≤ dist (γ u) (γ s) :=
      (c.continuousAt.continuousWithinAt.eventually (h (γ s)))
    change ∀ᶠ u in 𝓝[>] s, u ∈ S
    filter_upwards [t,self_mem_nhdsWithin] with u hu gt
    have o : s < u := gt
    apply (dist_triangle (f (γ u)) (f (γ s)) (f x)).trans
    exact (add_le_add (hu.trans (d s u o.le)) hs.1).trans (le_of_eq (by ring))
  have last := (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin start step
    (right_mem_Icc.mpr zero_le_one)
  simpa only [S,mem_setOf_eq,k,one_mul,dist_comm (f y) (f x)] using last

/-- Transfer a centered estimate through a compact parameter space. -/
theorem via_compact {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p : X → Y} (hp : Continuous p) (q : Function.Surjective p) {f : Y → Z}
    (h : ∀ x, ∀ᶠ z in 𝓝 x, dist (f (p z)) (f (p x)) ≤ dist (p z) (p x)) :
    LocallyShort f := by
  intro y
  let A := {z : X | dist (f (p z)) (f y) ≤ dist (p z) y}
  have avoid : y ∈ (p '' (interior A)ᶜ)ᶜ := by
    rintro ⟨x,hx,rfl⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (h x))
  filter_upwards [(hp.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds avoid]
    with z hz
  obtain ⟨u,rfl⟩ := q z
  have inside : u ∈ interior A := by
    by_contra no
    exact hz ⟨u,no,rfl⟩
  exact (show u ∈ A from interior_subset inside)

#print axioms LocallyShort.bound
#print axioms via_compact
end
end Klein.Hexagonal
