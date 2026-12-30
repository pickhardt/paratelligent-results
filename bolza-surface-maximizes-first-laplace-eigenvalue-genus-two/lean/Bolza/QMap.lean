import QClasses
import QForms

/-! # Period coordinates on smooth cohomology

Positivity makes the holomorphic and antiholomorphic columns complementary.
Consequently the period map is onto before one knows the dimension of
cohomology. An upper bound of four then gives injectivity.
-/
namespace Bolza.Geo.PeriodFrame
open PC PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts SmoothH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

variable (a : PeriodFrame)

def periods : Space →ₗ[ℂ] Ambient := LinearMap.pi fun i => integrate (a.reference i)

def evaluateOn (l : Cycle) (z : Ambient) : ℂ :=
  ∑ j, (a.hom.read Quintic.base (Quintic.base.loop l.x l.y) j : ℂ) * z j

theorem on_basis (i : Fin 4) (z : Ambient) : a.evaluateOn (a.reference i) z = z i := by
  have e : a.hom.read Quintic.base (Quintic.base.loop (a.reference i).x (a.reference i).y) =
      Pi.single i 1 := a.basis.separate.basis_read i
  unfold evaluateOn
  rw [e]
  simp [Pi.single_apply]

theorem determined {x : Space} {z : Ambient}
    (h : ∀ l : Cycle, integrate l x = a.evaluateOn l z) : a.periods x = z := by
  funext i
  exact (h (a.reference i)).trans (a.on_basis i z)

theorem realize_class (z : Ambient) :
    ∃ x : Space, ∀ l : Cycle, integrate l x = a.evaluateOn l z := by
  obtain ⟨β,hβ,h⟩ := a.unit_forms z
  refine ⟨exactForms.mkQ ⟨β,hβ⟩, fun l => ?_⟩
  rw [integrate_mk]
  exact h l

theorem periods_onto : Function.Surjective a.periods := by
  intro z
  obtain ⟨x,h⟩ := a.realize_class z
  exact ⟨x,a.determined h⟩

include a in
theorem rank_four (bound : BettiBound) : Module.finrank ℂ Space = 4 := by
  letI : FiniteDimensional ℂ Space := bound.1
  have r := a.periods.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr a.periods_onto,finrank_top] at r
  have t : Module.finrank ℂ Ambient = 4 := by simp [Ambient]
  rw [t] at r
  have k := bound.2
  omega

theorem periods_bijective (bound : BettiBound) : Function.Bijective a.periods := by
  letI : FiniteDimensional ℂ Space := bound.1
  have r : Module.finrank ℂ Space = Module.finrank ℂ Ambient := by
    rw [a.rank_four bound]
    simp [Ambient]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank r).mpr a.periods_onto,
    a.periods_onto⟩

def periodEquiv (bound : BettiBound) : Space ≃ₗ[ℂ] Ambient :=
  LinearEquiv.ofBijective a.periods (a.periods_bijective bound)

theorem every_cycle (bound : BettiBound) (x : Space) (l : Cycle) :
    integrate l x = a.evaluateOn l (a.periods x) := by
  obtain ⟨y,hy⟩ := a.realize_class (a.periods x)
  have e := (a.periods_bijective bound).1 (a.determined hy)
  exact (congrArg (integrate l) e.symm).trans (hy l)

#print axioms periods_onto
#print axioms periodEquiv
#print axioms every_cycle
end
end Bolza.Geo.PeriodFrame
