import IRiemannData

/-! # The pole-free case of the residue formula

For a differential of the first kind the alternating pairing of its
periods with another form of the first kind vanishes. The same is true
of the finite sum computing the local residue. Only a nonzero principal
part of the second differential can contribute.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge Filter Topology InfinityChart
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- The only requested residue identity has a genuine pole in the
second factor and no negative powers in the first. -/
def PoleResidue (c : IntegralHomology) : Prop :=
  ∀ P Q, LocalParameter P Q →
    ∀ f g : Diff, Regular f → Regular g →
    ∀ (a : Series P f) (b : Series P g),
      (∀ k < 0, a.coeff k = 0) → (∃ k < -1, b.coeff k ≠ 0) →
      ∀ z w, HasPeriods c f z → HasPeriods c g w →
        Bilinear.cross z w = 2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b

variable {P : ℂ → ℂ × ℂ} {Q : ℂ × ℂ → ℂ} {f g : Diff}
  {c : IntegralHomology} {z w : Ambient}

theorem InfinityChart.Series.pole_free (b : Series P g)
    (no : ¬ ∃ k < -1, b.coeff k ≠ 0) : ∀ k < 0, b.coeff k = 0 := by
  intro k hk
  by_cases eq : k = -1
  · rw [eq,b.residue]
  by_contra h
  exact no ⟨k,by omega,h⟩

theorem InfinityChart.Series.zero_residue (a : Series P f) (b : Series P g)
    (hb : ∀ k < 0, b.coeff k = 0) : a.finiteResidue b = 0 := by
  refine Finset.sum_eq_zero ?_
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [hb _ (by omega),mul_zero]

theorem PeriodPairing.residue_of_first (h : PeriodPairing c)
    (hp : LocalParameter P Q) (hf : Regular f) (hg : Regular g)
    (a : Series P f) (b : Series P g)
    (ha : ∀ k < 0, a.coeff k = 0) (hb : ∀ k < 0, b.coeff k = 0)
    (hz : HasPeriods c f z) (hw : HasPeriods c g w) :
    Bilinear.cross z w = 2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b := by
  rw [a.zero_residue b hb,mul_zero]
  exact (h.central ⟨hf,P,Q,hp,a.first ha⟩ ⟨hg,P,Q,hp,b.first hb⟩ hz hw).isotropic

theorem PoleResidue.extend (r : PoleResidue c) (h : PeriodPairing c)
    (hp : LocalParameter P Q) (hf : Regular f) (hg : Regular g)
    (a : Series P f) (b : Series P g) (ha : ∀ k < 0, a.coeff k = 0)
    (hz : HasPeriods c f z) (hw : HasPeriods c g w) :
    Bilinear.cross z w = 2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b := by
  by_cases e : ∃ k < -1, b.coeff k ≠ 0
  · exact r P Q hp f g hf hg a b ha e z w hz hw
  exact h.residue_of_first hp hf hg a b ha (b.pole_free e) hz hw

#print axioms PeriodPairing.residue_of_first
#print axioms PoleResidue.extend
end
end Bolza.Geo
