import GaugeBase
import RealGenerators

/-! Start with unrelated symplectic bases on the individual curves.
An isomorphism has to preserve periods up to integral symplectic
change of basis. A single representative in each orbit will fix the
coordinates used on the quotient. We keep the base curve unchanged. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

def Gauge.carries (g : Gauge) (U V : Submodule ℂ Ambient) : Prop :=
  ∀ z, z ∈ U ↔ Change.complexify g.e z ∈ V

/-- Integral cycles and their periods before descending to moduli.
The biconditional is the isomorphism criterion for polarized integral
Hodge structures, in arbitrary bases on each individual curve. -/
structure Separate where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  represent : ∀ (p : Quintic) (w : Lattice), ∃ x y, RegularLoop p.f x y ∧
    hom.read p (p.loop x y) = w
  rank : ∀ p : Quintic, p.branch.ncard = 6 → Module.finrank ℂ (paths p).plane = 2
  riemann : ∀ (p : Quintic) f g, p.FirstKind f → p.FirstKind g →
    cross ((paths p).period f) ((paths p).period g) = 0
  positive : ∀ p, ∀ v ∈ (paths p).plane, 0 ≤ (factor * cross v (bar v)).re
  classify : ∀ p q : Quintic, p.branch.ncard = 6 → q.branch.ncard = 6 →
    ((∃ m : Mobius, m.act '' p.branch = q.branch) ↔
      ∃ g : Gauge, g.carries (paths p).plane (paths q).plane)

structure Markings extends Separate where
  integrate : ∀ (p : Quintic) f, p.FirstKind f → ∀ x y, RegularLoop p.f x y →
    (∑ k, (hom.read p (p.loop x y) k : ℂ) * (paths p).period f k) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv x t * f (x t) / y t

namespace Markings
variable (s : Markings)

open Classical in
def representative (x : Moduli) : Quintic :=
  if x = Quintic.base.moduli then Quintic.base else (Quintic.onto x).choose

theorem represents (x : Moduli) : (representative x).moduli = x := by
  unfold representative
  split
  · exact Eq.symm ‹_›
  · exact (Quintic.onto x).choose_spec

theorem can_align (p : Quintic) :
    ∃ g : Gauge, g.carries (s.paths p).plane (s.paths (representative p.moduli)).plane ∧
      (p = Quintic.base → g = Gauge.id) := by
  by_cases e : p = Quintic.base
  · subst p
    have r : representative Quintic.base.moduli = Quintic.base := by
      unfold representative
      exact if_pos rfl
    exact ⟨Gauge.id,by intro z; rw [Gauge.id_complexify,r],fun _ => rfl⟩
  have w := (p.moduli_eq _).mp (represents p.moduli).symm
  obtain ⟨g,h⟩ := (s.classify p _ p.six (Quintic.six _)).mp w
  exact ⟨g,h,fun f => (e f).elim⟩

def change (p : Quintic) : Gauge := (s.can_align p).choose

theorem change_base : s.change Quintic.base = Gauge.id :=
  (s.can_align Quintic.base).choose_spec.2 rfl

theorem changes (p : Quintic) (z : Ambient) :
    z ∈ (s.paths p).plane ↔
      Change.complexify (s.change p).e z ∈ (s.paths (representative p.moduli)).plane :=
  (s.can_align p).choose_spec.1 z

/-- Representatives of the four new basis vectors by actual loops,
so the new coordinates continue to be computed by line integrals. -/
def basis (p : Quintic) (i : Fin 4) :=
  s.represent p ((s.change p).inv.act (Pi.single i 1))

def aligned (p : Quintic) : Paths p where
  x i := (s.basis p i).choose
  y i := (s.basis p i).choose_spec.choose
  regular i := (s.basis p i).choose_spec.choose_spec.1

theorem basis_read (p : Quintic) (i : Fin 4) :
    (s.change p).act (s.hom.read p (p.loop ((s.aligned p).x i) ((s.aligned p).y i))) =
      Pi.single i 1 :=
  (congrArg (s.change p).act (s.basis p i).choose_spec.choose_spec.2).trans
    ((s.change p).act_inv _)

theorem period (p : Quintic) (f : ℂ → ℂ) (hf : p.FirstKind f) :
    (s.aligned p).period f = Change.complexify (s.change p).e ((s.paths p).period f) := by
  funext i
  have e := s.integrate p f hf _ _ ((s.aligned p).regular i)
  rw [← (s.change p).pair, s.basis_read] at e
  simpa [Paths.period,Pi.single_apply] using e.symm

theorem plane (p : Quintic) :
    (s.aligned p).plane = (s.paths (representative p.moduli)).plane := by
  ext z
  constructor
  · intro hz
    obtain ⟨f,hf,rfl⟩ := (s.aligned p).generators z hz
    rw [s.period p f hf]
    exact (s.changes p _).mp ((s.paths p).mem hf)
  · intro hz
    obtain ⟨y,rfl⟩ := (Change.complexify (s.change p).e).surjective z
    obtain ⟨f,hf,rfl⟩ := (s.paths p).generators y ((s.changes p _).mpr hz)
    rw [← s.period p f hf]
    exact (s.aligned p).mem hf

#print axioms change_base
#print axioms period
#print axioms plane
end Markings
end
end Bolza.Geo
