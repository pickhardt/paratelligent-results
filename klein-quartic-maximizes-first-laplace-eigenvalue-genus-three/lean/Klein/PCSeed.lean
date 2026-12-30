import PAAverage
import PBTrace

/-! A nonzero equivariant harmonic field from the action on canonical
quadrics. No values on a chamber or Gram matrices are part of the data. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open Symmetry.Fano
structure Generator (a : Triangulation H μ ν g) where
  frame : FrameLaws a slides
  disks : Trivialization μ
  sign : disks.orientation = a.light
  light : Continuous a.light
  canonical : CanonicalBasis a disks

namespace Generator
variable {a} (b : Generator a)

theorem exists_seed : ∃ v : SixIndex → a.chamber.T → ℂ, (∃ i t, v i t ≠ 0) ∧
    ∀ i, a.develop (six true) v i ∈ harmonicSpace b.disks := by
  obtain ⟨f,s,hf,hs⟩ := b.canonical.nonzero
  refine ⟨a.initial f s,?_,?_⟩
  · by_contra hn
    push_neg at hn
    apply hs
    change a.average f s s = 0
    rw [← a.reynolds]
    funext x
    simp [develop,hn]
  · intro i
    rw [a.reynolds]
    have e : a.average f s i = ∑ k, (six true).R k i s •
        (fun x => f (a.move slides k x)) := by
      funext x
      simp only [average,sum_apply,Pi.smul_apply]
    rw [e]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hf k))

def seed : Seed a where
  frame := b.frame
  disks := b.disks
  sign := b.sign
  light := b.light
  v := b.exists_seed.choose
  nonzero := b.exists_seed.choose_spec.1
  continuous i := (b.exists_seed.choose_spec.2 i).1
  gen :=
    { q := fun i x => ((b.exists_seed.choose_spec.2 i).2 x).choose
      holo := fun i x => ((b.exists_seed.choose_spec.2 i).2 x).choose_spec.1
      change := fun i x => ((b.exists_seed.choose_spec.2 i).2 x).choose_spec.2 }

#print axioms seed
end Generator
end Tiles.Triangulation
end
end Klein.Stability
