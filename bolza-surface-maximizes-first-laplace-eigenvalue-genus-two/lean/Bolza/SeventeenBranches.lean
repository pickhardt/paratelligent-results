import SixteenSheets
import Mathlib.Topology.IsLocalHomeomorph

/-! # Finite branches over a compact subset of a local homeomorphism

A branch centered over x can leave the compact set when the base point
moves. Conversely, every nearby preimage in the compact set belongs to
one of the branches at x. This follows by removing their open domains
from the compact set and projecting the remainder. -/
namespace Bolza.Tube
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {p : Y → X} {s : Set Y}

theorem fiber_list (hs : IsCompact s) (hp : IsLocalHomeomorph p) :
    ∃ L : X → Finset Y, ∀ x y, y ∈ L x ↔ y ∈ s ∧ p y = x := by
  classical
  choose e he hpeq using hp
  obtain ⟨I,hI⟩ := hs.elim_finite_subcover (fun i => (e i).source)
    (fun i => (e i).open_source) (fun y _ => mem_iUnion.mpr ⟨y,he y⟩)
  have finite (x : X) : {y | y ∈ s ∧ p y = x}.Finite := by
    apply (I.finite_toSet.image (fun i => (e i).symm x)).subset
    rintro y ⟨hy,rfl⟩
    obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp (hI hy)
    refine ⟨i,hi,?_⟩
    rw [hpeq i]
    exact (e i).left_inv hy'
  exact ⟨fun x => (finite x).toFinset, fun x y => (finite x).mem_toFinset⟩

variable [T2Space Y] [T2Space X]

theorem branches (hs : IsCompact s) (hp : IsLocalHomeomorph p) (L : X → Finset Y)
    (hL : ∀ x y, y ∈ L x ↔ y ∈ s ∧ p y = x) (x : X) :
    ∃ u : Y → X → Y,
      (∀ y ∈ L x, u y x = y ∧ ContinuousAt (u y) x ∧ ∀ᶠ z in 𝓝 x, p (u y z) = z) ∧
      ∀ᶠ z in 𝓝 x, Set.BijOn (fun y => u y z)
        {y | y ∈ L x ∧ u y z ∈ s} (↑(L z) : Set Y) := by
  classical
  have cp := hp.continuous
  choose e he hpeq using hp
  let u : Y → X → Y := fun y => (e y).symm
  have inv (y : Y) (hy : y ∈ L x) :
      u y x = y ∧ ContinuousAt (u y) x ∧ ∀ᶠ z in 𝓝 x, p (u y z) = z := by
    have hpx := ((hL x y).mp hy).2
    rw [hpeq y] at hpx
    have ht : x ∈ (e y).target := hpx ▸ (e y).map_source (he y)
    refine ⟨?_,(e y).symm.continuousAt ht,?_⟩
    · rw [← hpx]
      exact (e y).left_inv (he y)
    · filter_upwards [(e y).open_target.mem_nhds ht] with z hz
      rw [hpeq y]
      exact (e y).right_inv hz
  refine ⟨u,inv,?_⟩
  have hi : ∀ᶠ z in 𝓝 x, ∀ i ∈ L x, ∀ j ∈ L x, u i z = u j z → i = j := by
    refine (eventually_all_finset _).mpr (fun i hi => (eventually_all_finset _).mpr ?_)
    intro j hj
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ _ => eq
    · have ne : u i x ≠ u j x := by rw [(inv i hi).1,(inv j hj).1]; exact eq
      filter_upwards [((inv i hi).2.1.ne_iff_eventually_ne (inv j hj).2.1).mp ne] with z hz
      exact fun h => (hz h).elim
  have hm : ∀ᶠ z in 𝓝 x, ∀ i ∈ L x, p (u i z) = z :=
    (eventually_all_finset _).mpr (fun i h => (inv i h).2.2)
  let U := ⋃ i ∈ L x, (e i).source
  have ho : IsOpen U := isOpen_biUnion fun i _ => (e i).open_source
  have hc := ((hs.diff ho).image cp).isClosed
  have hn : x ∉ p '' (s \ U) := by
    rintro ⟨y,⟨hy,h⟩,eq⟩
    exact h (mem_iUnion₂.mpr ⟨y,(hL x y).mpr ⟨hy,eq⟩,he y⟩)
  filter_upwards [hi,hm,hc.isOpen_compl.mem_nhds hn] with z hi' hm' hz
  refine ⟨fun y hy => (hL z _).mpr ⟨hy.2,hm' y hy.1⟩,
    fun i hi j hj => hi' i hi.1 j hj.1,?_⟩
  intro y hy
  obtain ⟨h,eq⟩ := (hL z y).mp hy
  have inU : y ∈ U := by
    by_contra h'
    exact hz ⟨y,⟨h,h'⟩,eq⟩
  obtain ⟨i,a,b⟩ := mem_iUnion₂.mp inU
  have hy' : u i z = y := by
    rw [← eq,hpeq i]
    exact (e i).left_inv b
  exact ⟨i,⟨a,hy'.symm ▸ h⟩,hy'⟩

#print axioms fiber_list
#print axioms branches
end
end Bolza.Tube
