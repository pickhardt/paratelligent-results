import GaugeBase
import GeoReferenceRead

/-! The integral marking change preserves both Riemann relations.
For a homeomorphism it acts on the source and target separately,
whether that map preserves or reverses orientation. -/
namespace Bolza.Geo.Gauge
open PeriodHodge PC.MarkedCycles
noncomputable section
set_option maxHeartbeats 1800000

variable (g h : Gauge)

private theorem scalar_ext (f k : Ambient →ₗ[ℂ] ℂ)
    (h : ∀ u : Lattice, f (Change.castVec u) = k (Change.castVec u)) : f = k := by
  apply LinearMap.ext
  intro x
  have e : (∑ i : Fin 4, x i • Change.castVec (Pi.single i 1)) = x := by
    funext j
    simp [Change.castVec,Finset.sum_apply,Pi.single_apply]
  rw [← e]
  simp only [map_sum,map_smul,h]

theorem preserve (u v : Ambient) :
    cross (Change.complexify g.e u) (Change.complexify g.e v) = cross u v := by
  have f (x : Lattice) :
      (cross (Change.complexify g.e (Change.castVec x))).comp (Change.extend g.e) =
        cross (Change.castVec x) := by
    apply scalar_ext
    intro y
    rw [LinearMap.comp_apply,Change.compatible,Change.on_lattice,cross_int,
      cross_int,g.symp x y]
  have k : (cross.flip (Change.complexify g.e v)).comp (Change.extend g.e) = cross.flip v := by
    apply scalar_ext
    intro x
    exact DFunLike.congr_fun (f x) v
  exact DFunLike.congr_fun k u

theorem hermitian (x y : Ambient) :
    cross (Change.complexify g.e x) (bar (Change.complexify g.e y)) = cross x (bar y) := by
  rw [show bar (Change.complexify g.e y) = Change.complexify g.e (bar y) from (Change.real _ _).symm,
    preserve]

/-- g changes coordinates on the target, h on the source. -/
def adjust (e : Change) : Change := (g.e.symm.trans e).trans h.e

theorem adjust_symp (e : Change)
    (he : ∀ u v, symplectic u v = symplectic (e u) (e v)) (u v : Lattice) :
    symplectic u v = symplectic (g.adjust h e u) (g.adjust h e v) :=
  (g.inv.symp u v).trans ((he _ _).trans (h.symp _ _))

theorem adjust_sign (e : Change)
    (he : (∀ u v, symplectic u v = symplectic (e u) (e v)) ∨
      (∀ u v, symplectic u v = -symplectic (e u) (e v))) :
    (∀ u v, symplectic u v = symplectic (g.adjust h e u) (g.adjust h e v)) ∨
      (∀ u v, symplectic u v = -symplectic (g.adjust h e u) (g.adjust h e v)) := by
  rcases he with p|n
  · exact Or.inl (g.adjust_symp h e p)
  · right
    intro u v
    exact (g.inv.symp u v).trans ((n _ _).trans (congrArg Neg.neg (h.symp _ _)))

theorem adjust_complexify (e : Change) (z : Ambient) :
    Change.complexify (g.adjust h e) (Change.complexify g.e z) =
      Change.complexify h.e (Change.complexify e z) := by
  change Change.extend ((g.e.symm.trans e).trans h.e) (Change.extend g.e z) =
    Change.extend h.e (Change.extend e z)
  rw [← Change.comp,← Change.comp,LinearMap.comp_apply,LinearMap.comp_apply,Change.inv]

theorem adjust_act (e : Change) (w : Lattice) :
    g.act (transpose e w) = transpose (g.adjust h e) (h.act w) := by
  apply separate
  intro z
  obtain ⟨u,rfl⟩ := (Change.complexify g.e).surjective z
  rw [pair,← dual,← dual,adjust_complexify,pair]

#print axioms preserve
#print axioms hermitian
#print axioms adjust_sign
#print axioms adjust_act
end
end Bolza.Geo.Gauge
