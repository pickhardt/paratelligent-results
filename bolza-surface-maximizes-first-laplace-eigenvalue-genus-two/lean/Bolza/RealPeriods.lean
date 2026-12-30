import RealRiemann
import RealBranch
import RealCurveSeparation

/-! The period plane is the span of the integrals of regular
differentials f(x) dx/y in chosen symplectic bases. The bases over
a single moduli point are chosen compatibly. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

structure Paths (p : Quintic) where
  x : Fin 4 → ℝ → ℂ
  y : Fin 4 → ℝ → ℂ
  regular : ∀ i, RegularLoop p.f (x i) (y i)

namespace Paths
variable {p : Quintic} (b : Paths p)

def period (f : ℂ → ℂ) : Ambient := fun k =>
  ∫ t in Set.Ioc (0:ℝ) 1, deriv (b.x k) t * f (b.x k t) / b.y k t

def plane : Submodule ℂ Ambient :=
  Submodule.span ℂ (b.period '' {f | p.FirstKind f})

theorem mem {f : ℂ → ℂ} (hf : p.FirstKind f) : b.period f ∈ b.plane :=
  Submodule.subset_span ⟨f,hf,rfl⟩

theorem isotropic (h : ∀ f g, p.FirstKind f → p.FirstKind g →
    cross (b.period f) (b.period g) = 0) :
    ∀ v ∈ b.plane, ∀ w ∈ b.plane, cross v w = 0 := by
  intro v hv w hw
  have h₁ (f) (hf : p.FirstKind f) : cross (b.period f) w = 0 := by
    change w ∈ LinearMap.ker (cross (b.period f))
    apply (Submodule.span_le.mpr _ : b.plane ≤ LinearMap.ker (cross (b.period f))) hw
    rintro _ ⟨g,hg,rfl⟩
    exact h f g hf hg
  change v ∈ LinearMap.ker (cross.flip w)
  apply (Submodule.span_le.mpr _ : b.plane ≤ LinearMap.ker (cross.flip w)) hv
  rintro _ ⟨f,hf,rfl⟩
  exact h₁ f hf
end Paths

/-- Integral bases, de Rham comparison, Riemann relations, the dimension
from Riemann–Roch, descent in compatible bases and global Torelli on the
six branch points. None of these fields mentions the coefficient box. -/
structure PeriodLaws where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  basis : ∀ (p : Quintic) i, hom.read p (p.loop ((paths p).x i) ((paths p).y i)) = Pi.single i 1
  integrate : ∀ (p : Quintic) f, p.FirstKind f → ∀ x y, RegularLoop p.f x y →
    (∑ k, (hom.read p (p.loop x y) k : ℂ) * (paths p).period f k) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv x t * f (x t) / y t
  rank : ∀ p : Quintic, p.branch.ncard = 6 → Module.finrank ℂ (paths p).plane = 2
  riemann : ∀ (p : Quintic) f g, p.FirstKind f → p.FirstKind g →
    cross ((paths p).period f) ((paths p).period g) = 0
  positive : ∀ p, ∀ v ∈ (paths p).plane, 0 ≤ (factor * cross v (bar v)).re
  compatible : ∀ p q : Quintic, ∀ m : Mobius, m.act '' p.branch = q.branch →
    (paths p).plane = (paths q).plane
  torelli : ∀ p q : Quintic, p.branch.ncard = 6 → q.branch.ncard = 6 → ∀ e : Change,
    (∀ u v, symplectic u v = symplectic (e u) (e v)) →
    (∀ v, v ∈ (paths p).plane ↔ Change.complexify e v ∈ (paths q).plane) →
    ∃ m : Mobius, m.act '' p.branch = q.branch

namespace PeriodLaws
variable (s : PeriodLaws)

def plane (x : Moduli) : Submodule ℂ Ambient :=
  Quotient.lift (fun p => (s.paths p).plane)
    (by rintro p q ⟨m,hm⟩; exact s.compatible p q m hm) x

theorem plane_eq (p : Quintic) : s.plane p.moduli = (s.paths p).plane := rfl

def fiber (x : Moduli) : PeriodSpace where
  hol := s.plane x
  rank := by
    obtain ⟨p,rfl⟩ := Quintic.onto x
    exact s.rank p p.six
  riemann := by
    obtain ⟨p,rfl⟩ := Quintic.onto x
    exact (s.paths p).isotropic (s.riemann p)

def theory : HodgeTheory where
  hom := s.hom
  fiber := s.fiber
  positive x := by
    obtain ⟨p,rfl⟩ := Quintic.onto x
    exact s.positive p
  deRham p := {
    period := (s.paths p).period
    hol := fun _ e => (s.paths p).mem e
    integral := s.integrate p }
  globalTorelli p q := s.torelli p q p.six q.six

#print axioms Paths.isotropic
#print axioms theory
end PeriodLaws
end
end Bolza.Geo
