import RealFamilyTopology
import RealSeparation

/-! The concrete family of compact curves over the open parameter disk.
Each fiber has exactly one point outside the affine chart. The total
space is Hausdorff and second countable in the gluing topology. -/
namespace Bolza.Geo
open PC PC.Parameters TwoCharts Set Topology
noncomputable section
set_option maxHeartbeats 1400000

namespace RealFamily
variable (a : Parameters)

instance hausdorff : T2Space (Total a) :=
  coverHausdorff (cover a) (first_open a) (second_open a) (overlap a)

instance countable : SecondCountableTopology (Total a) :=
  coverCountable (cover a) (first_open a) (second_open a)

theorem view_injective : Function.Injective (view a) := by
  intro t w h
  cases t with
  | north b =>
    cases w with
    | north c => simpa [view] using h
    | finite v => simp [view] at h
  | finite u =>
    cases w with
    | north c => simp [view] at h
    | finite v =>
      have e : u.val.1 = v.val.1 ∧ u.val.2 = v.val.2 := by simpa [view] using h
      exact congrArg Total.finite (Subtype.ext (Prod.ext e.1 e.2))

theorem infinity_over (z : ParamDisk) (t : Total a) :
    proj a t = z ∧ t ∉ range (first a) ↔ t = Total.north z := by
  constructor
  · rintro ⟨e,h⟩
    cases t with
    | north b => exact congrArg Total.north e
    | finite u => exact (h ⟨u,affine_at a _ u.property⟩).elim
  · rintro rfl
    refine ⟨rfl,?_⟩
    rintro ⟨u,hu⟩
    unfold first at hu
    rw [affine_at _ _ u.property] at hu
    contradiction

theorem overlap_iff (u : Zone) (hu : u ∈ points ParamDisk a.poly)
    (v : Zone) (hv : v ∈ points ParamDisk a.reciprocalFamily) :
    affine a u = infinity a v ↔ u.2.1 ≠ 0 ∧ v = change u := by
  constructor
  · intro e
    have h := (overlap a u hu v hv e).1
    exact ⟨h,infinity_inj a hv (to_second _ _ hu h) (e.symm.trans (from_first _ _ h))⟩
  · rintro ⟨h,rfl⟩
    exact from_first _ _ h

theorem proper : IsProperMap (proj a) := disk_proper (cover a)

theorem compact_fiber (z : ParamDisk) : IsCompact (proj a ⁻¹' {z}) :=
  (cover a).compact_preimage continuous_subtype_val isCompact_singleton

#print axioms view_injective
#print axioms infinity_over
#print axioms overlap_iff
#print axioms proper
#print axioms compact_fiber
end RealFamily

/-- The family used by the fibration and period comparisons. -/
def actual (a : Parameters) : SurfaceFamily a where
  T := RealFamily.Total a
  cover := RealFamily.cover a
  affine := RealFamily.first_open a
  infinity := RealFamily.second_open a
  overlap := RealFamily.overlap a

theorem actual_product (a : Parameters) (eh : ClassicalEhresmann) :
    Nonempty (DiskProduct (actual a).cover.π) :=
  ((actual a).disk eh).has_product

#print axioms actual
#print axioms actual_product
end
end Bolza.Geo
