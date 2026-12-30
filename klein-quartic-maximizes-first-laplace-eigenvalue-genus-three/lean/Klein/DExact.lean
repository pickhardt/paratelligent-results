import DRadial
import DJump

/-! Local radial distances and the fibers of the actual metric quotient. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

theorem exact_radius (p : Marking) (x : Raw) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, (net p).gap x y < R →
      ∃ z, Free p x z ∧ sheet z = sheet y ∧
        (net p).gap x y = dist (view p z) (view p y) := by
  obtain ⟨R,hR,k⟩ := common_radius (p:=p) (lift_radius p) x
  refine ⟨R,hR,fun y hy => ?_⟩
  have h := radial_bound hR k y
  obtain ⟨z,f,s,d⟩ := radial_witness (lt_of_le_of_lt h hy)
  refine ⟨z,f,s,le_antisymm ?_ (d.symm.le.trans h)⟩
  change dist ((net p).point x) ((net p).point y) ≤ _
  rw [free_eq f]
  exact (net p).realized (direct p s)

theorem point_iff_free {p : Marking} {x y : Raw} :
    (net p).point x = (net p).point y ↔ Free p x y := by
  refine ⟨fun h => ?_,free_eq⟩
  obtain ⟨R,hR,k⟩ := exact_radius p x
  have d : (net p).gap x y = 0 := dist_eq_zero.mpr h
  obtain ⟨z,f,s,e⟩ := k y (d.trans_lt hR)
  exact free_trans f (direct_zero s (dist_eq_zero.mp (e.symm.trans d)))

theorem sheet_injective {p : Marking} {x y : Raw} (h : sheet x = sheet y) :
    (net p).point x = (net p).point y ↔ view p x = view p y :=
  ⟨fun a => free_view (point_iff_free.mp a) h,fun a => free_eq (direct_zero h a)⟩

theorem centered_radius (p : Marking) (x : Raw) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, sheet x = sheet y → dist (view p x) (view p y) < R →
      (net p).gap x y = dist (view p x) (view p y) := by
  obtain ⟨R,hR,k⟩ := exact_radius p x
  refine ⟨R,hR,fun y s d => ?_⟩
  obtain ⟨z,f,t,e⟩ := k y (lt_of_le_of_lt ((net p).le (.one (direct p s))) d)
  rw [e,free_view (Chain.back f) (t.trans s.symm)]

#print axioms point_iff_free
end
end Klein.Hexagonal
