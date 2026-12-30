import BSeam

namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! The regular closed region picked out by its boundary circles. -/
namespace Seams
variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] {n : ℕ} {x : X}
    (s : Seams x n)

theorem openedMiddle : IsOpen s.middle := s.shut.isOpen_compl.connectedComponentIn

theorem in_region {u : X} (hu : u ∈ s.region) (a : u ∉ s.holes) : u ∈ s.middle := by
  by_contra h
  let v : Exterior s.holes := ⟨_,x,s.away,rfl⟩
  exact a ((v.frontier_subset s.shut ⟨hu,fun k => h (interior_subset k)⟩).1
    |> (show closure s.holes ⊆ s.holes from closure_minimal (Subset.refl _) s.shut))

theorem negative (i : Fin n) {p : ℝ × ℝ} (h : p.2 < 0) : s.chart i p ∉ s.region :=
  fun a => s.exterior_sample i h (s.in_region a (s.off i p h.ne))

theorem edge (i : Fin n) (t : ℝ) : s.chart i (t,0) ∈ frontier s.region := by
  have c : Continuous (fun r : ℝ => s.chart i (t,r)) :=
    (s.cont i).comp (continuous_const.prodMk continuous_id')
  have l : s.chart i (t,0) ∈ closure s.middle :=
    (show MapsTo (fun r : ℝ => s.chart i (t,r)) (Ioi 0) s.middle from fun _ h => s.interior_sample i h).closure c (by simp [closure_Ioi])
  have r : s.chart i (t,0) ∈ closure s.regionᶜ :=
    (show MapsTo (fun r : ℝ => s.chart i (t,r)) (Iio 0) s.regionᶜ from fun _ h => s.negative i h).closure c (by simp [closure_Iio])
  rw [closure_compl] at r
  exact ⟨subset_closure l,r⟩

theorem frontier_eq : frontier s.region = s.holes := by
  ext u
  constructor
  · intro e
    by_contra h
    have a := e.1
    rw [show closure s.region = s.region from isClosed_closure.closure_eq] at a
    exact e.2 (interior_maximal subset_closure s.openedMiddle (s.in_region a h))
  · intro h
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp h
    exact s.edge i t

theorem inner_eq : interior s.region = s.middle := by
  apply Subset.antisymm _ (interior_maximal subset_closure s.openedMiddle)
  intro u h
  apply s.in_region (interior_subset h)
  rw [←s.frontier_eq]
  exact fun q => q.2 h

theorem collar (i : Fin n) :
    range (s.chart i) \ s.region = s.chart i '' ((univ : Set ℝ) ×ˢ Iio (0:ℝ)) := by
  ext u
  constructor
  · rintro ⟨⟨⟨t,r⟩,rfl⟩,h⟩
    refine ⟨(t,r),⟨trivial,?_⟩,rfl⟩
    rcases lt_trichotomy r 0 with q | rfl | q
    · exact q
    · exact (h (show s.chart i (t,0) ∈ s.region from by
        have e := (s.edge i t).1
        rwa [show closure s.region = s.region from isClosed_closure.closure_eq] at e)).elim
    · exact (h (subset_closure (s.interior_sample i q))).elim
  · rintro ⟨p,h,rfl⟩
    exact ⟨mem_range_self _,s.negative i h.2⟩

def pieces : Collars s.region (Fin n) where
  closed := isClosed_closure
  full := by rw [s.inner_eq];rfl
  inner := by rw [s.inner_eq];exact isConnected_connectedComponentIn_iff.mpr s.away
  circle := rims s.chart
  nonempty _ := Set.range_nonempty _
  separate := s.separate
  boundary := s.frontier_eq
  collar i := range (s.chart i)
  open_collar i := (s.opened i).isOpen_range
  contains _ _ := by rintro ⟨t,rfl⟩; exact mem_range_self _
  outer i := by
    rw [s.collar i]
    exact (isConnected_univ.prod isConnected_Iio).image _ (s.cont i).continuousOn

#print axioms pieces
end Seams
end
end Klein.Primitive.Lifted.Darts
