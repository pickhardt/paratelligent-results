import NineteenSurface
import NineteenBoundary

/-! # Turning the local glued functions into spectral test vectors -/
namespace Bolza.Quasi.Surface
open Lens MeasureTheory Radial
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
variable {X : Type} [MeasurableSpace X]
    {p : X → ℂ → X} {μ : Measure X} {t : Family} {d : ℕ}

structure Join (μ : Measure X) (p : X → ℂ → X) (t : Family) (d : ℕ) where
  raw : Fin d → X → ℝ
  f : Fin d → X → ℝ
  meas : ∀ i, MemLp (raw i) 2 μ
  localForm : ∀ i, ∀ᵐ x ∂μ, DiskGlued t (raw i x) (chart p (f i) x)
  seams : ∀ i x, ¬ DiskGlued t (raw i x) (chart p (f i) x) →
    BoundarySum t (chart p (f i) x)

namespace Join
variable (a : Join μ p t d)
theorem smooth (i : Fin d) : C2 p (a.f i) := by
  intro x
  by_cases h : DiskGlued t (a.raw i x) (chart p (a.f i) x)
  · exact h.glued.smooth
  exact (a.seams i x h).smooth
theorem germ (centered : ∀ x, p x 0 = x) (i : Fin d) (x : X)
    (hl : DiskGlued t (a.raw i x) (chart p (a.f i) x)) :
    ∃ l : Local, a.raw i x = l.e₀.raw t l.p ∧
      a.f i x = l.e₀.raw t l.p + l.diff t ∧
      lap p (a.f i) x - eigen t.idx * a.f i x = l.defect t := by
  have h := hl.glued
  have k := h.data (AtJet.ofSmooth h.smooth)
  have eq : chart p (a.f i) x 0 = a.f i x := by simp [chart,Tube.scaled,centered]
  rw [eq] at k
  exact k
variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ] (s : Resolution μ p)
def poly (i : Fin d) := (a.meas i).toLp (a.raw i)
def function (i : Fin d) : Lp ℝ 2 μ :=
  (ltwo (μ := μ) (s.calculus.intrinsic _ (a.smooth i)).1).toLp (a.f i)
def error (i : Fin d) := fun x => lap p (a.f i) x - eigen t.idx * a.f i x
omit [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ] in
include s in
theorem error_cont (i : Fin d) : Continuous (a.error i) := by
  obtain ⟨h,_,k⟩ := s.calculus.intrinsic _ (a.smooth i)
  exact k.sub (continuous_const.mul h)
def residual (i : Fin d) : Lp ℝ 2 μ :=
  (ltwo (μ := μ) (a.error_cont s i)).toLp (a.error i)
theorem function_ae (i : Fin d) : (a.function s i : X → ℝ) =ᵐ[μ] a.f i := MemLp.coeFn_toLp _
theorem residual_ae (i : Fin d) : (a.residual s i : X → ℝ) =ᵐ[μ] a.error i := MemLp.coeFn_toLp _

theorem representatives (centered : ∀ x, p x 0 = x) (i : Fin d) :
    ∀ᵐ z ∂μ, ∃ l : Local, a.poly i z = l.e₀.raw t l.p ∧
      a.function s i z = l.e₀.raw t l.p + l.diff t ∧ a.residual s i z = l.defect t := by
  filter_upwards [MemLp.coeFn_toLp (a.meas i),a.function_ae s i,a.residual_ae s i,a.localForm i] with z u v w localH
  change a.poly i z = a.raw i z at u
  rw [u,v,w]
  exact a.germ centered i z localH

def fields (vol : μ.real Set.univ = 4*Real.pi) (centered : ∀ x, p x 0=x) :
    Lens.Fields (s.model vol) (withZero s.lam) t d where
  p := a.poly
  f := a.function s
  R := a.residual s
  weak := fun i k => (s.integration μ).weak (c := eigen t.idx)
    (s.calculus.weak (ν:=μ) (a.smooth i)) (a.function_ae s i) (a.residual_ae s i) k
  localData := a.representatives s centered

#print axioms fields
end Join
end
end Bolza.Quasi.Surface
