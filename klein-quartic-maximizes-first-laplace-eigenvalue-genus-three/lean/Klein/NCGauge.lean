import NVFlux
import NCSeed

/-! # Infinitesimal reparametrization of the projected column

The two Hessian traces are supplied by the same Laplace operator that
defines the spectral projection. The integration laws apply before
restricting to any one eigenspace. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 280000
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

open Gauge
def jet (z : H) (i : ComplexTest.I) (x : S) : Gauge.Jet :=
  ⟨a.eval.val z x i, a.eval.dx z x i, a.eval.dy z x i,
    a.hess z x false false i, a.hess z x false true i, a.hess z x true true i⟩

omit [TopologicalSpace S] in
theorem trace_jet (i : ComplexTest.I) :
    ∀ᵐ x ∂μ, (a.jet a.projected i x).xx + (a.jet a.projected i x).yy =
      -(g:ℂ) * (a.jet a.projected i x).f := by
  have eq : a.domain.lap a.projected = g • a.domain.u a.projected :=
    (a.spectrum.operators.first (a.domain.u a.f)).2
  filter_upwards [a.laplace a.projected,a.inclusion a.projected] with x hx hi
  rw [eq,map_smul,Pi.smul_apply,hi] at hx
  have e := congrArg (fun u : Vec => u i) hx
  simp only [PiLp.smul_apply,PiLp.sub_apply,PiLp.neg_apply,Complex.real_smul] at e
  simp only [jet,neg_mul,e]
  rw [neg_sub,sub_neg_eq_add,add_comm]

namespace Seed
variable {a} (d : Seed a)

structure GaugeData (d : Seed a) (m : S → ℂ) where
  y : Parts
  W : S → Flow
  split : ∀ᵐ x ∂μ, m x = d.field y x + strain (W x)
  integrable : Integrable (fun x => strain (W x)) μ
  smooth : (S → Gauge.Jet) → Prop
  component : ∀ z, d.frame.vectors.smooth z → ∀ i, smooth (a.jet z i)
  law : IBP μ smooth W

namespace GaugeData
variable {d} {m : S → ℂ} (b : GaugeData d m)

theorem zero (i j : ComplexTest.I) :
    Integrable (fun x => a.point i j x (strain (b.W x))) μ ∧
    (∫ x, a.point i j x (strain (b.W x)) ∂μ) = 0 := by
  have t := b.law.invariant (g := g) (f := a.jet a.projected i) (k := a.jet a.projected j) (b.component _ d.frame.regular i) (b.component _ d.frame.regular j)
    (a.trace_jet i) (a.trace_jet j)
  exact t

variable [CompactSpace S] [BorelSpace S]
theorem matrix (i j : ComplexTest.I) : a.variation m i.val j.val =
    d.matrix.combine b.y i.val j.val := by
  rw [a.entry,d.integral]
  have e : (fun x => a.point i j x (m x)) =ᵐ[μ]
      fun x => a.point i j x (d.field b.y x) + a.point i j x (strain (b.W x)) := by
    filter_upwards [b.split] with x hx
    rw [hx,map_add]
  rw [integral_congr_ae e,integral_add (d.frame.integrable (d.continuous_field _) i j)
    (b.zero i j).1,(b.zero i j).2,add_zero]

#print axioms matrix
end GaugeData
end Seed
end Tiles.Triangulation
end
end Klein.Stability
