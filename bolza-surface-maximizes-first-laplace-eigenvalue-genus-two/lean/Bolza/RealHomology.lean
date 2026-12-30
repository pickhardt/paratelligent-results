import RealCycles
import RealCurveTopology
import RealModuli
import RealInfinity
import GeoCentral

/-! The input laws are imposed on the compactified polynomial curves.
The lattice of each surface is read in a chosen symplectic basis.
No transport data on a family are supplied. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

/-- Integral homology and the topological naturality of intersection.
Orientation-reversing homeomorphisms are allowed. -/
structure IntegralHomology where
  read : ∀ p : Quintic, (unitInterval → p.Curve) → Lattice
  free : ∀ (p : Quintic) (H : unitInterval → unitInterval → p.Curve),
    Continuous (Function.uncurry H) → (∀ s, H s 1 = H s 0) → read p (H 0) = read p (H 1)
  natural : ∀ (p q : Quintic) (f : p.Curve ≃ₜ q.Curve), ∃ e : Change,
    ((∀ u v, symplectic u v = symplectic (e u) (e v)) ∨
      (∀ u v, symplectic u v = -symplectic (e u) (e v))) ∧
    ∀ l : unitInterval → p.Curve, Continuous l → l 1 = l 0 →
      read q (f ∘ l) = transpose e (read p l)

def IntegralHomology.cycles (c : IntegralHomology) : Cycles where
  read := c.read
  free p Z _ _ _ d H hc he := by
    apply c.free p (fun u => d.homeo.symm ∘ H u)
    · exact d.homeo.symm.continuous.comp hc
    · intro s; exact congrArg d.point.symm (he s)
  natural p q Z _ _ _ d g := by
    obtain ⟨e,h,k⟩ := c.natural p q (d.homeo.trans g.homeo.symm)
    refine ⟨e,h,?_⟩
    intro l hl cl
    have a := k (d.homeo.symm ∘ l) (d.homeo.symm.continuous.comp hl)
      (congrArg d.homeo.symm cl)
    have b : (d.homeo.trans g.homeo.symm) ∘ (d.homeo.symm ∘ l) = g.point.symm ∘ l := by
      funext t; simp only [Function.comp_apply,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]; rfl
    rw [b] at a
    exact a

/-- A choice of periods for each isomorphism class. The Torelli conclusion
is an actual projective transformation of the full branch divisor. -/
structure HodgeTheory where
  hom : IntegralHomology
  fiber : Moduli → PeriodSpace
  positive : ∀ x, ∀ v ∈ (fiber x).hol, 0 ≤ (factor * cross v (bar v)).re
  deRham : ∀ p : Quintic, hom.cycles.Abelian p (fiber p.moduli)
  globalTorelli : ∀ p q : Quintic, ∀ e : Change,
    (∀ u v, symplectic u v = symplectic (e u) (e v)) →
    (∀ v, v ∈ (fiber p.moduli).hol ↔ Change.complexify e v ∈ (fiber q.moduli).hol) →
    ∃ m : Mobius, m.act '' p.branch = q.branch

namespace HodgeTheory
variable (h : HodgeTheory)

theorem torelli : Torelli h.fiber := by
  intro x y
  obtain ⟨p,rfl⟩ := Quintic.onto x
  obtain ⟨q,rfl⟩ := Quintic.onto y
  intro e hp hc
  exact (Quintic.moduli_eq p q).2 (h.globalTorelli p q e hp hc)

end HodgeTheory

/-- Single-pole bilinear relation in a verified analytic chart. The
basis is chosen disjoint from the ramification locus. -/
structure Meromorphic (c : IntegralHomology) where
  basis : Fin 4 → Cycle
  deRham : ∀ f : Bilinear.Diff, Bilinear.Regular f → Nonempty (Bilinear.Expansion f) →
    ∀ v : Cycle, (∑ k, (c.read Quintic.base (Quintic.base.loop v.x v.y) k : ℂ) *
      Bilinear.rawPeriods basis f k) =
        ∫ t in Set.Ioc (0:ℝ) 1, deriv v.x t * f (v.x t) (v.y t)
  residue : ∀ P Q, InfinityChart.IsChart P Q →
    ∀ f g : Bilinear.Diff, Bilinear.Regular f → Bilinear.Regular g →
    ∀ (a : Bilinear.Expansion f) (b : Bilinear.Expansion g), (∀ k < 0, a.coeff k = 0) →
      Bilinear.cross (Bilinear.rawPeriods basis f) (Bilinear.rawPeriods basis g) =
        2 * (Real.pi:ℂ) * Complex.I * Bilinear.productResidue a.coeff b.coeff

def Meromorphic.data {c : IntegralHomology} (m : Meromorphic c) : Homology where
  basis := m.basis
  classOf := c.cycles.start
  deRham := m.deRham
  bilinear := m.residue _ _ InfinityChart.chart

#print axioms IntegralHomology.cycles
#print axioms HodgeTheory.torelli
#print axioms Meromorphic.data
end
end Bolza.Geo
