import Unmarked
import Natural

/-! Compare the four image loops with the two columns of the moving
quintic. An arbitrary integral basis may be used in the intermediate
computation. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

def contour (a : Parameters) (j : Fin 2) (i : Fin 4) : ℂ :=
  ∫ t in Set.Ioc (0:ℝ) 1, deriv (circles i).x t * ((circles i).x t ^ j.val) /
    (circles i).moving a 1 t

theorem contour_read (a : Parameters) (j : Fin 2) :
    Fixed.periods (Fixed.column a j) = contour a j :=
  Fixed.readout.apply_symm_apply _

def Separate.matches (s : Separate) (a : Parameters) (q : Quintic)
    (f : Quintic.base.Curve ≃ₜ q.Curve) : Prop :=
  ∀ j : Fin 2, ∃ g, q.FirstKind g ∧ ∀ i : Fin 4,
    (∑ k, (s.hom.read q (f ∘ Quintic.base.loop (circles i).x (circles i).y) k : ℂ) *
      (s.paths q).period g k) = contour a j i

namespace Separate
variable (s : Separate) (b : SinglePole s.hom) {q : Quintic}
  {f : Quintic.base.Curve ≃ₜ q.Curve} {e : Gauge}

theorem matches_iff (a : Parameters)
    (act : ∀ l : unitInterval → Quintic.base.Curve, Continuous l → l 1 = l 0 →
      s.hom.read q (f ∘ l) = transpose e.e (s.hom.read Quintic.base l)) :
    s.matches a q f ↔ s.plane b q e = Fixed.movingPlane a := by
  have rank : Module.finrank ℂ (s.plane b q e) = 2 :=
    (((Change.complexify e.e).trans b.meromorphic.data.reference.marking).finrank_map_eq _).trans
      (s.rank q q.six)
  have eq (g : ℂ → ℂ) (i : Fin 4) :
      (∑ k, (s.hom.read q (f ∘ Quintic.base.loop (circles i).x (circles i).y) k : ℂ) *
        (s.paths q).period g k) =
      Fixed.periods (b.meromorphic.data.reference.marking
        (Change.complexify e.e ((s.paths q).period g))) i := by
    rw [act _ (base_loop _) (base_closed _),← dual,Reference.compare]
    rfl
  rw [eq_comm,← Fixed.plane_iff a _ rank]
  constructor
  · intro h j
    obtain ⟨g,hg,w⟩ := h j
    refine ⟨(s.paths q).period g,(s.paths q).mem hg,?_⟩
    apply Fixed.bijective.1
    rw [contour_read]
    exact funext (fun i => (eq g i).symm.trans (w i))
  · intro h j
    obtain ⟨z,hz,p⟩ := h j
    obtain ⟨g,hg,rfl⟩ := (s.paths q).generators z hz
    refine ⟨g,hg,fun i => ?_⟩
    change b.meromorphic.data.reference.marking
      (Change.complexify e.e ((s.paths q).period g)) = Fixed.column a j at p
    rw [eq g i,p,contour_read]

#print axioms matches_iff
end Separate
end
end Bolza.Geo
