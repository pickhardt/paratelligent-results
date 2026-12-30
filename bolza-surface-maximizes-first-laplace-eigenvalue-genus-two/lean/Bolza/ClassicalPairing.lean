import CentralPairing

/-! The single-pole and wedge laws are stated for the period functional
on integral homology. Any regular representatives of the four standard
classes recover that functional by integration. The same representatives
therefore work simultaneously for every first- and second-kind form. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve Filter Topology InfinityChart
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

def HasPeriods (c : IntegralHomology) (f : Diff) (z : Ambient) : Prop :=
  ∀ v : Cycle, (∑ k, (c.read Quintic.base (Quintic.base.loop v.x v.y) k : ℂ) * z k) =
    ∫ t in Set.Ioc (0:ℝ) 1, deriv v.x t * f (v.x t) (v.y t)

structure BilinearLaws (ρ : Point → ℝ) (c : IntegralHomology) : Prop where
  deRham : ∀ P Q, LocalParameter P Q → ∀ f : Diff, Regular f → Nonempty (Series P f) →
    ∃ z, HasPeriods c f z
  residue : ∀ P Q, LocalParameter P Q →
    ∀ f g : Diff, Regular f → Regular g →
    ∀ (a : Series P f) (b : Series P g),
      (∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f) →
      ∀ z w, HasPeriods c f z → HasPeriods c g w →
        Bilinear.cross z w = 2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b
  finite : ∀ f, FirstForm f → MemLp (coefficient ρ f) 2 (SheetArea.measure ρ)
  wedge : ∀ f g, FirstForm f → FirstForm g →
    ∀ z w, HasPeriods c f z → HasPeriods c g w →
      Geo.cross z (bar w) = -2 * Complex.I * ⟪asForm ρ g,asForm ρ f⟫_ℂ

variable {ρ : Point → ℝ} {c : IntegralHomology} (k : BilinearLaws ρ c)
    (B : Fin 4 → Cycle)
    (h : ∀ j, c.read Quintic.base (Quintic.base.loop (B j).x (B j).y) = Pi.single j 1)

include h in
theorem HasPeriods.coordinates {f : Diff} {z : Ambient} (hz : HasPeriods c f z) :
    z = rawPeriods B f := by
  funext i
  have e := hz (B i)
  rw [h i] at e
  simpa [Pi.single_apply,rawPeriods] using e

include h in
theorem HasPeriods.unique {f : Diff} {z w : Ambient}
    (hz : HasPeriods c f z) (hw : HasPeriods c f w) : z = w :=
  (hz.coordinates B h).trans (hw.coordinates B h).symm

namespace BilinearLaws

include k h in
theorem raw {P : ℂ → ℂ × ℂ} {Q : ℂ × ℂ → ℂ}
    (hp : LocalParameter P Q) {f : Diff} (hf : Regular f) (a : Nonempty (Series P f)) :
    HasPeriods c f (rawPeriods B f) := by
  obtain ⟨z,hz⟩ := k.deRham _ _ hp _ hf a
  rw [← hz.coordinates B h]
  exact hz

include k h in
theorem first_raw {f : Diff} (hf : FirstForm f) : HasPeriods c f (rawPeriods B f) := by
  obtain ⟨reg,P,Q,hp,ext⟩ := hf
  obtain ⟨a,_⟩ := InfinityChart.taylor ext
  exact k.raw B h hp reg ⟨a⟩

def pole : SinglePole c where
  basis := B
  deRham _ _ hp _ hf a := k.raw B h hp hf a
  residue P Q hp f g hf hg a b ha := k.residue P Q hp f g hf hg a b ha _ _
    (k.raw B h hp hf ⟨a⟩) (k.raw B h hp hg ⟨b⟩)

theorem central : CentralPairing ρ (k.pole B h) where
  finite := k.finite
  wedge f g hf hg := k.wedge f g hf hg _ _ (k.first_raw B h hf) (k.first_raw B h hg)

#print axioms HasPeriods.coordinates
#print axioms HasPeriods.unique
#print axioms pole
#print axioms central
end BilinearLaws
end
end Bolza.Geo
