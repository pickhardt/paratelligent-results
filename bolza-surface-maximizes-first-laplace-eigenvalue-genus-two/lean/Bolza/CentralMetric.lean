import CentralMonic

/-! Gram comparison without a compatibility assumption between the
period plane and the full space of first-kind differentials. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

structure CentralPairing (ρ : Point → ℝ) {c : IntegralHomology} (b : SinglePole c) : Prop where
  finite : ∀ f, FirstForm f → MemLp (coefficient ρ f) 2 (SheetArea.measure ρ)
  wedge : ∀ f g, FirstForm f → FirstForm g →
    Geo.cross (rawPeriods b.basis f) (bar (rawPeriods b.basis g)) =
      -2 * Complex.I * ⟪asForm ρ g,asForm ρ f⟫_ℂ

namespace CentralPairing
variable {ρ : Point → ℝ} (s : PeriodLaws) {b : SinglePole s.hom}
    (k : CentralPairing ρ b) (d : Density ρ)

include k in
theorem value (f : Diff) (e : Holomorphic f) :
    ∀ᵐ x ∂SheetArea.measure ρ, asForm ρ f x =
      f (abscissa x) (ordinate x) / Real.sqrt (ρ x) := by
  have a := k.finite f (firstForm e)
  rw [asForm,dif_pos a]
  exact a.coeFn_toLp

include k d in
theorem canonical : b.meromorphic.data.reference.Canonical where
  iso i j := (s.paths Quintic.base).isotropic (s.riemann _) _ (s.central_mem b i) _ (s.central_mem b j)
  gram i j := by
    have f := monic_holomorphic i.val i.isLt
    have g := monic_holomorphic j.val j.isLt
    have eq := k.wedge _ _ (firstForm f) (firstForm g)
    rw [d.sheets.pair _ (value s k) _ _ f g] at eq
    exact (congrArg (factor * ·) eq).trans (monic_normalization i j)

end CentralPairing

theorem Reference.Canonical.of_cross {r : Reference} (p : r.Canonical)
    (L : Submodule ℂ Ambient) (e : ∀ i, r.raw i ∈ L)
    (v : Ambient) (h : ∀ j, Geo.cross v (r.raw j) = 0) : v ∈ L := by
  have vanish (j : Fin 2) : (r.marking v).2 j = 0 := by
    have q := p.pairing v (r.raw j)
    rw [h, mul_zero,r.raw_read] at q
    fin_cases j <;> simp [omega,Pi.single_apply,Fixed.scale_ne] at q ⊢ <;> exact q
  rw [← r.undo v,r.synth,vanish,vanish,zero_smul,zero_smul,add_zero,add_zero]
  exact L.smul_mem _ (L.add_mem (L.smul_mem _ (e 0)) (L.smul_mem _ (e 1)))

#print axioms CentralPairing.canonical
#print axioms Reference.Canonical.of_cross
end
end Bolza.Geo
