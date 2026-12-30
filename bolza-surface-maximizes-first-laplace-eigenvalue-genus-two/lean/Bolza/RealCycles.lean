import RealQuintic
import GeoSymplectic

/-! Ordinary homology of the compactified curves in integral bases.

The topological input concerns any two realizations of any two smooth
quintics on a common Hausdorff space. Either orientation is allowed.
The coordinates are contravariant on cohomology and covariant on loops. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory
open Filter Topology
noncomputable section
set_option maxHeartbeats 2200000

namespace Quintic
variable (p : Quintic)

def loop (x y : ℝ → ℂ) : unitInterval → p.Curve := p.aff ∘ param x y

/-- Regularity of f(x) dx/y on a monic quintic, tested in local analytic
parametrizations at both finite points and the point at infinity. -/
structure FirstKind (f : ℂ → ℂ) : Prop where
  affine : ∀ (x y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ x t → AnalyticAt ℂ y t →
    (∀ᶠ s in 𝓝 t, y s ^ 2 = p.f (x s)) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, y s ≠ 0 → g s = f (x s) * deriv x s / y s
  infinity : ∀ (u v : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ u t → AnalyticAt ℂ v t →
    (∀ᶠ s in 𝓝 t, v s ^ 2 = p.rev (u s)) → u t = 0 →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, v s ≠ 0 → u s ≠ 0 →
        g s = f (1 / u s) * deriv (fun r => 1 / u r) s / (v s / u s^3)

theorem target_rev (a : Parameters) : (target a).rev = a.reciprocal := by
  funext u
  by_cases k : u = 0
  · simp [rev,k,Parameters.reciprocal]
  rw [rev,a.reciprocal_eq k]
  rfl

theorem first {a : Parameters} {f : ℂ → ℂ} (h : a.RegularForm f) : (target a).FirstKind f where
  affine := h.affine
  infinity := by rw [target_rev]; exact h.infinity

variable {Z : Type} [TopologicalSpace Z]
theorem Charts.loop_cont (d : p.Charts Z) {x y : ℝ → ℂ} (l : RegularLoop p.f x y) :
    Continuous (d.point ∘ p.loop x y) := by
  have hx : ContinuousOn x (Set.Icc (0:ℝ) 1) :=
    fun t ht => (l.diff t ht).continuousAt.continuousWithinAt
  have h : Continuous (param x y) :=
    (continuousOn_iff_continuous_restrict.mp hx).prodMk
      (continuousOn_iff_continuous_restrict.mp l.lift)
  exact d.aff_cont.comp_continuous h (fun t => l.onCurve t t.property)
end Quintic

/-- These are the standard homotopy law and the action of an arbitrary
homeomorphism of closed surfaces on symplectic bases, up to orientation. -/
structure Cycles where
  read : ∀ p : Quintic, (unitInterval → p.Curve) → Lattice
  free : ∀ (p : Quintic) (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    (d : p.Charts Z) (H : unitInterval → unitInterval → Z),
    Continuous (Function.uncurry H) → (∀ s, H s 1 = H s 0) →
      read p (d.point.symm ∘ H 0) = read p (d.point.symm ∘ H 1)
  natural : ∀ (p q : Quintic) (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    (d : p.Charts Z) (g : q.Charts Z), ∃ e : Change,
    ((∀ u v, symplectic u v = symplectic (e u) (e v)) ∨
      (∀ u v, symplectic u v = -symplectic (e u) (e v))) ∧
    ∀ l : unitInterval → Z, Continuous l → l 1 = l 0 →
      read q (g.point.symm ∘ l) = transpose e (read p (d.point.symm ∘ l))

namespace Cycles
variable (c : Cycles)

def start (v : Cycle) := c.read Quintic.base (Quintic.base.loop v.x v.y)

/-- Standard de Rham comparison for the entire class of smooth monic
quintics, in the same coordinates used to read their integral cycles. -/
structure Abelian (p : Quintic) (L : PeriodSpace) where
  period : (ℂ → ℂ) → Ambient
  hol : ∀ f, p.FirstKind f → period f ∈ L.hol
  integral : ∀ f, p.FirstKind f → ∀ x y, RegularLoop p.f x y →
    (∑ k, (c.read p (p.loop x y) k : ℂ) * period f k) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv x t * f (x t) / y t
end Cycles

#print axioms Quintic.first
#print axioms Quintic.Charts.loop_cont
end
end Bolza.Geo
