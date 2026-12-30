import MDistance
import MWSurface
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Deriving the weak cylinder identity from smooth restrictions

For each form-domain test take a smooth approximating sequence.
Integrate each restriction along a full cylinder period, adding
the two sides of the core. This gives the function H of actual
normal distance. The two weak limits below express ordinary
volume and energy change of variables separately. The relation
between these limits is proved here by integration by parts. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

variable {lam : ℝ} {W : Primitive.Weak lam C.Point} {A : Area W}

open Filter Topology Cylinder
namespace Restrictions

def knot (i : ℕ) : ℝ := Real.arsinh (i/6 : ℝ)
def sourceTerm (H : ℝ → ℝ) (b : Field) (i : ℕ) :=
  ∫ r in knot i..knot (i+1), H r * (cosh r * b i (arg i r))
def energyTerm (H : ℝ → ℝ) (j : Field) (i : ℕ) :=
  ∫ r in knot i..knot (i+1), deriv H r * j i (arg i r)

variable {H : ℝ → ℝ} {f j b : Field}
def smoothTest (H : ℝ → ℝ) := Differentiable ℝ H ∧ Continuous (deriv H)
theorem panel (u : smoothTest H) (v : Divergence f j b) (i : ℕ) (hi : i ∈ range 15) :
    sourceTerm H b i + energyTerm H j i = H (knot (i+1)) * j i 1 - H (knot i) * j i 0 := by
  have cont : Continuous (j i ∘ arg i) :=
    continuous_iff_continuousAt.mpr (fun r => (v.jet i hi r).2.continuousAt)
  have B : Continuous (fun r => cosh r * b i (arg i r)) :=
    Real.continuous_cosh.mul ((v.continuous i hi).comp (by unfold arg;fun_prop))
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=knot i) (b:=knot (i+1)) (u.1.continuous.continuousOn) cont.continuousOn
    (fun r _ => (u.1 r).hasDerivAt) (fun r _ => (v.jet i hi r).2)
    (u.2.intervalIntegrable _ _) (B.intervalIntegrable _ _)
  have p : arg i (knot i) = 0 := by rw [arg,knot,sinh_arsinh];ring
  have q : arg i (knot (i+1)) = 1 := by rw [arg,knot,sinh_arsinh,Nat.cast_add,Nat.cast_one];ring
  simp only [Function.comp_apply,p,q] at e
  exact eq_sub_iff_add_eq.mp e

def edge (H : ℝ → ℝ) (j : Field) (i : ℕ) :=
  if i = 15 then H (knot i) * j 14 1 else H (knot i) * j i 0

theorem by_parts (u : smoothTest H) (v : Divergence f j b) :
    (∑ i ∈ range 15, sourceTerm H b i) + (∑ i ∈ range 15, energyTerm H j i) = 0 := by
  have e (i : ℕ) (hi : i ∈ range 15) :
      sourceTerm H b i + energyTerm H j i = edge H j (i+1) - edge H j i := by
    have lt := mem_range.mp hi
    rw [panel u v i hi,edge,edge,if_neg (Nat.ne_of_lt (mem_range.mp hi))]
    split
    · have h : i = 14 := by omega
      rw [h]
    · have h : i ∈ range 14 := mem_range.mpr (by omega)
      rw [(v.join i h).2]
  rw [← sum_add_distrib,sum_congr rfl e,sum_range_sub]
  simp [edge,v.ends.1,v.ends.2.2]
end Restrictions

open Restrictions

/-- Smooth angular averages of approximating tests. The limits can be
verified by an independent change of variables for each of the two
pairings and density of smooth functions in the form domain. -/
structure Pullback (D : Pairing A) (B : Local (C:=C) A) where
  H : ℕ → (C.Point → ℝ) → ℕ → ℝ → ℝ
  smooth : ∀ i h, W.domain h → ∀ n, smoothTest (H i h n)
  member : letI := A.measurable
    ∀ i (hi : l i / 2 ∈ box) f j b, Divergence f j b →
    W.domain (B.single i hi f)
  mass_limit : letI := A.measurable
    ∀ i (hi : l i / 2 ∈ box) h, W.domain h → ∀ b, regular b →
    Integrable (fun x => h x*B.single i hi b x) A.μ ∧
    Tendsto (fun n => ∑ k ∈ range 15, sourceTerm (H i h n) b k) atTop
      (𝓝 (ip A h (B.single i hi b)))
  energy_limit : letI := A.measurable
    ∀ i (hi : l i / 2 ∈ box) h, W.domain h → ∀ f j b, Divergence f j b →
    Tendsto (fun n => ∑ k ∈ range 15, energyTerm (H i h n) j k) atTop
      (𝓝 (D.form h (B.single i hi f)))

theorem Pullback.green {D : Pairing A} {B : Local (C:=C) A} (p : Pullback D B) :
    Green A D B := by
  letI := A.measurable
  intro i hi f j b v
  refine ⟨p.member i hi f j b v,fun h hh => ?_⟩
  obtain ⟨hInt,u⟩ := p.mass_limit i hi h hh b v.continuous
  refine ⟨hInt,eq_neg_of_add_eq_zero_left ?_⟩
  have t := u.add (p.energy_limit i hi h hh f j b v)
  refine tendsto_nhds_unique t ?_
  have step (n : ℕ) := by_parts (p.smooth i h hh n) v
  simp only [step]
  exact tendsto_const_nhds

variable {torus : ℕ → ℕ → ℕ → Prop} {q : Primitive.SurfaceData lam l torus}

def fromRestrictions (area : @Volume l q.cycles.toCover q.area.measurable q.area.μ)
    (center : Recenter q.cycles.toFamily) (D : Pairing (C:=q.cycles.toFamily) q.area)
    (p : letI := q.area.measurable
         ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback D (C:=q.cycles.toFamily) ⟨sys,sorted,area,center⟩)
    (m : ∀ S, q.domains.genus S = 1 → q.domains.holes S = 1 → Nonempty (Marking q.domains S)) :
    Data q :=
  ⟨area,center,D,fun sys sorted => (p sys sorted).green,m⟩

#print axioms Restrictions.by_parts
#print axioms Pullback.green
#print axioms fromRestrictions

end Window
end
end Klein.Spline.Deck.Patches
/-! Alternate global statement with the smooth restriction hypotheses,
so that the user of this version supplies no cylinder Green identity. -/
namespace Klein.SpectralSurface
open Spline.Deck.Patches.Window MeasureTheory Stability
attribute [local instance] Base.normed Base.inner
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5900000
set_option maxRecDepth 36000
variable {X M E S B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

structure WithRestrictions (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
  lam : ℕ → ℝ
  first : lam 0 = eig x
  l : ℕ → ℝ
  torus : ℕ → ℕ → ℕ → Prop
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  raw : Primitive.SurfaceData (eig x) l torus
  normal : Sys.Normal raw.area (l 0)
  area : @Spline.Deck.Patches.Volume l raw.cycles.toCover raw.area.measurable raw.area.μ
  center : Recenter raw.cycles.toFamily
  pair : Pairing (C:=raw.cycles.toFamily) raw.area
  limits : letI := raw.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=raw.cycles.toFamily) ⟨sys,sorted,area,center⟩
  marking : ∀ U, raw.domains.genus U = 1 → raw.domains.holes U = 1 →
    Nonempty (Marking raw.domains U)
  cut : l 18 < 4.19 → Free torus → Pants.GeometricCuts atlas x raw.cycles

def WithRestrictions.competitor (w : WithRestrictions atlas eig x) : Competitor atlas eig x :=
  ⟨w.lam,w.first,w.l,w.torus,w.ordered,w.sorted,w.crossing,w.selberg,w.raw,w.normal,
    fromRestrictions (q:=w.raw) w.area w.center w.pair w.limits w.marking,w.cut⟩


#print axioms WithRestrictions.competitor
end
end Klein.SpectralSurface
