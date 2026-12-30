import RLayout

/-! All comparisons between frame coordinates now take place first
on the disk, modulo a deck motion. The maps on the algebraic curve
are consequences of the fiber relation. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

theorem direct_norm (e : Bool) (z : ℂ) : ‖direct e z‖ = ‖z‖ := by
  cases e <;> simp [direct_value]

theorem act_inside (L : Symmetry.G → Motion) (k : Symmetry.G) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskAct L k z‖ < 1 := (L k).maps (by rwa [direct_norm])

namespace Layout
variable (r : Layout a)
def image (x : S) (z : ℂ) := r.cover.disk.F (r.site x z)

theorem site_in (x : S) {z : ℂ} (hz : ‖z‖ < 1) : ‖r.site x z‖ < 1 :=
  act_inside _ _ ((r.base (a.basePoint x)).maps hz)

theorem center_in (x : S) : ‖r.center x‖ < 1 := r.site_in x (by simp)

theorem point_valid (x : S) : Cone (r.point x) :=
  r.cover.disk.valid _ (r.center_in x)

def proj (x : S) := ofCone (r.point x) (r.point_valid x)

theorem project (x y : S) :
    r.proj x = r.proj y ↔ SamePoint (r.point x) (r.point y) :=
  ofCone_eq _ _

theorem fiber (x y : S) :
    r.proj x = r.proj y ↔ Related r.cover.deck (r.center x) (r.center y) :=
  (r.project x y).trans (r.cover.fibers _ _ (r.center_in x) (r.center_in y))

theorem at_move (k : Symmetry.G) (x : S) (z : ℂ) (hz : ‖z‖ < 1) :
    SamePoint (r.image (a.move slides k x) z)
      (r.cover.disk.F (diskAct r.cover.lift k (r.site x z))) := by
  apply (r.cover.fibers _ _ (r.site_in _ hz) (act_inside _ _ (r.site_in _ hz))).mpr
  unfold site
  rw [a.base_move]
  exact r.cover.product k (a.label x) _ (a.label_times k x) _ ((r.base _).maps hz)

theorem translate (k : Symmetry.G) {x y : S} {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : SamePoint (r.image x z) (r.image y w)) :
    SamePoint (r.image (a.move slides k x) z) (r.image (a.move slides k y) w) := by
  have u := r.site_in x hz
  have v := r.site_in y hw
  have t := r.cover.normal k _ _ u v ((r.cover.fibers _ _ u v).mp h)
  exact (r.at_move k x z hz).trans
    (((r.cover.fibers _ _ (act_inside _ _ u) (act_inside _ _ v)).mpr t).trans
      (r.at_move k y w hw).symm)

theorem permutes (k : Symmetry.G) {x y : S} (h : r.proj x = r.proj y) :
    r.proj (a.move slides k x) = r.proj (a.move slides k y) :=
  (r.project _ _).mpr (r.translate k (z:=0) (w:=0) (by simp) (by simp) ((r.project x y).mp h))

omit [TopologicalSpace S] in
theorem has_point (a : Triangulation H μ ν g) : Nonempty S := by
  by_contra h
  letI : IsEmpty S := ⟨fun x => h ⟨x⟩⟩
  have e := a.chamber.area_total
  have v : (Set.univ : Set S) = ∅ := Set.eq_empty_of_isEmpty _
  rw [v,measureReal_empty] at e
  linarith [Real.pi_pos]

end Layout
end
end Klein.Stability.Tiles.Triangulation
