import IAllPeriods
import ICentralMass

/-! # Classical inputs for the period computation

The single-pole formula is kept separate from the first-kind
relation. Only the latter is needed to find the period plane. -/
namespace Bolza.Geo
open PC PC.Bilinear PC.MarkedCycles PeriodHodge MeasureTheory PeriodSym.Curve Filter Topology InfinityChart
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

structure PoleLaws (c : IntegralHomology) : Prop where
  deRham : ∀ P Q, LocalParameter P Q → ∀ f : Diff, Regular f → Nonempty (Series P f) →
    ∃ z, HasPeriods c f z
  residue : ∀ P Q, LocalParameter P Q →
    ∀ f g : Diff, Regular f → Regular g →
    ∀ (a : Series P f) (b : Series P g),
      (∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f) →
      ∀ z w, HasPeriods c f z → HasPeriods c g w →
        Bilinear.cross z w = 2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b

namespace PoleLaws
variable {ρ : Point → ℝ} {c : IntegralHomology}
  (k : PoleLaws c) (h : PeriodPairing c) (d : Density ρ)

include k in
theorem first {f : Diff} (hf : FirstForm f) : ∃ z, HasPeriods c f z := by
  obtain ⟨reg,P,Q,hp,ext⟩ := hf
  obtain ⟨a,_⟩ := InfinityChart.taylor ext
  exact k.deRham _ _ hp _ reg ⟨a⟩

include k h d in
theorem finite (f : Diff) (hf : FirstForm f) : MemLp (coefficient ρ f) 2 (SheetArea.measure ρ) := by
  obtain ⟨z,hz⟩ := k.first hf
  exact (h.central hf hf hz hz).finite hf.1 d

include k h d in
theorem value (f : Diff) (hf : FirstForm f) :
    ∀ᵐ p ∂SheetArea.measure ρ, asForm ρ f p = SheetArea.coeff (Equiv.refl Point) ρ f p := by
  have a := k.finite h d f hf
  rw [asForm,dif_pos a]
  exact a.coeFn_toLp

include k h d in
theorem bilinear : BilinearLaws ρ c where
  deRham := k.deRham
  residue := k.residue
  finite := k.finite h d
  wedge f g hf hg z w hz hw := by
    rw [(h.central hf hg hz hw).central,RealL2.metric,
      d.sheets.pairing _ (k.value h d f hf) (k.value h d g hg)]
    exact (L2.integrable_inner (𝕜 := ℂ) (asForm ρ g) (asForm ρ f)).congr
      (Eventually.of_forall fun _ => RCLike.inner_apply' _ _)

#print axioms bilinear
end PoleLaws

structure PeriodBasis where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  represent : ∀ (p : Quintic) (w : Lattice), ∃ x y, RegularLoop p.f x y ∧
    hom.read p (p.loop x y) = w
  primitives : Natural.Primitives hom paths
  pairing : PeriodPairing hom
  classify : ∀ p q : Quintic, p.branch.ncard = 6 → q.branch.ncard = 6 →
    ((∃ m : Mobius, m.act '' p.branch = q.branch) ↔
      ∃ g : Gauge, g.carries (paths p).plane (paths q).plane)

namespace PeriodBasis
variable (a : PeriodBasis)

theorem paired (p : Quintic) : (a.paths p).Pairing := a.pairing.of_primitives a.primitives p

def separate : Separate where
  hom := a.hom
  paths := a.paths
  represent := a.represent
  rank p _ := (a.paired p).rank
  riemann p f g hf hg := (a.paired p f g hf hg).isotropic
  positive p := (a.paired p).nonneg
  classify := a.classify

#print axioms separate
end PeriodBasis
end
end Bolza.Geo
