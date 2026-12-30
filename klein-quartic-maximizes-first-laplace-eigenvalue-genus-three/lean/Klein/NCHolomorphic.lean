import NCSeed

/-! The real space of harmonic Beltrami fields is defined on the entire disk
atlas. Its definition is independent of the representation and seed. -/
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

def harmonicSpace (b : Trivialization μ) : Submodule ℝ (S → ℂ) where
  carrier := {v | Continuous v ∧ ∀ x, ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (_root_.Metric.ball 0 1) ∧
    ∀ z, ‖z‖ < 1 → b.read x z (v (b.pt x z)) = b.factor x z * q z}
  zero_mem' := by
    refine ⟨continuous_const,fun x => ⟨fun _ => 0,differentiableOn_const _,?_⟩⟩
    intros
    simp [Trivialization.read]
  add_mem' := by
    rintro u v ⟨cu,hu⟩ ⟨cv,hv⟩
    refine ⟨cu.add cv,fun x => ?_⟩
    obtain ⟨q,dq,eq⟩ := hu x
    obtain ⟨p,dp,ep⟩ := hv x
    refine ⟨fun z => q z + p z,dq.add dp,fun z hz => ?_⟩
    rw [Pi.add_apply,Trivialization.read_add,eq z hz,ep z hz,mul_add]
  smul_mem' := by
    rintro c v ⟨cv,hv⟩
    refine ⟨(continuous_const (y:=c)).smul cv,fun x => ?_⟩
    obtain ⟨q,dq,eq⟩ := hv x
    refine ⟨fun z => c • q z,dq.const_smul c,fun z hz => ?_⟩
    rw [Pi.smul_apply,mul_smul_comm,← eq z hz]
    unfold Trivialization.read
    split <;> simp [Complex.real_smul]

theorem Seed.mem {a : Triangulation H μ ν g} (d : Seed a) (z : Parts) :
    d.field z ∈ harmonicSpace d.disks := by
  refine ⟨d.continuous_field z,fun x => ⟨fun t => d.gp.poly z.1 x t + d.gm.poly z.2 x t,
    (d.gp.analytic z.1 x).add (d.gm.analytic z.2 x),fun t h => ?_⟩⟩
  rw [Seed.field,Trivialization.read_add,d.gp.expand _ x t h,d.gm.expand _ x t h,mul_add]

#print axioms Seed.mem
end Tiles.Triangulation
end
end Klein.Stability
