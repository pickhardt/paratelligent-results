import PExcise
import PPeResidue
import PLaPrimitive

/-! # The remaining bilinear input in contour form

All periods are actual integrals on four fixed cycles. The test in the
first slot is either dx/y or x dx/y. The boundary integral is taken with
positive orientation in a parameter at the point at infinity.
-/
namespace Bolza.Geo
open PC PC.Bilinear PC.MarkedCycles PeriodHodge InfinityChart Filter Topology MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 11000

/-- The contour identity for the two holomorphic modes and a differential
with an actual pole. The primitive need only be given near zero. -/
def MonicContour (B : Fin 4 → Cycle) : Prop :=
  ∀ p q, LocalParameter p q →
  ∀ g : Diff, Regular g → Nonempty (Series p g) →
    (¬ ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G =ᶠ[𝓝[≠] (0:ℂ)] differential p g) →
    ∀ i : Fin 2, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential p (monic i.val) t) t) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
        Bilinear.cross (rawPeriods B (monic i.val)) (rawPeriods B g) =
          ∮ t in C((0:ℂ),r), F t * differential p g t

namespace PeriodFrame
variable (a : PeriodFrame)

def reference : Fin 4 → Cycle := a.basis.separate.basis

theorem coords {f : Diff} {z : Ambient} (hz : HasPeriods a.hom f z) :
    z = rawPeriods a.reference f :=
  HasPeriods.coordinates _ a.basis.separate.basis_read hz

theorem monic_period (i : Fin 2) :
    HasPeriods a.hom (monic i.val) ((a.paths Quintic.base).period (fun x => x^i.val)) := by
  intro v
  have l : RegularLoop Quintic.base.f v.x v.y :=
    ⟨v.diff,v.smooth,v.y_cont,v.closedX,v.closedY,v.equation,v.y_ne⟩
  simpa only [monic,mul_div_assoc] using a.primitives.integrate _ _ (base_pow i) _ _ l

theorem columns (c d : ℂ) :
    (a.paths Quintic.base).period (fun x => c+d*x) =
      c • rawPeriods a.reference (monic 0) + d • rawPeriods a.reference (monic 1) := by
  have e := a.coords (a.monic_period 0)
  have u := a.coords (a.monic_period 1)
  norm_num at e u
  rw [← e,← u]
  let b := a.paths Quintic.base
  let f := fun _ : ℂ => (1:ℂ)
  let g := fun x : ℂ => x
  have hf : Quintic.base.FirstKind f := by simpa [f] using base_pow 0
  have hg : Quintic.base.FirstKind g := by simpa [g] using base_pow 1
  have h : (fun x : ℂ => c+d*x) = c • f + d • g := by funext x; simp [f,g]
  rw [h,b.period_add (hf.smul c) (hg.smul d),b.period_smul,b.period_smul]

theorem cross_linear (c d : ℂ) (v : Ambient) :
    Bilinear.cross ((a.paths Quintic.base).period (fun x => c+d*x)) v =
      c * Bilinear.cross (rawPeriods a.reference (monic 0)) v +
      d * Bilinear.cross (rawPeriods a.reference (monic 1)) v := by
  rw [a.columns]
  simp only [Bilinear.cross,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms coords
#print axioms monic_period
#print axioms columns
#print axioms cross_linear
end PeriodFrame
end
end Bolza.Geo
