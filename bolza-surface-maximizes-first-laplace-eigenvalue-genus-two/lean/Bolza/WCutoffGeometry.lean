import WCutoffLens
import WCutoffScale
import WCenterRaw
import NineteenLocal

/-! # Local gluing using the polynomial and mirror certificates

The same two cutoff functions as in the scalar gluing are used for
the quadratic coefficients. A change of oriented coordinates pulls
back a quadratic coefficient by the square of the derivative.
The local input here consists of scalar cutoffs, polynomial germs,
and their frame identifications on the two mirror lenses.
-/
namespace Bolza.Quasi.Weight
open Radial Lens Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000

/-- The unit complex number accounts for the row sign and phase.
A chart with the opposite orientation is written in conjugated
coordinates before applying this definition. -/
def PolynomialGerm (F : ℂ → ℂ) : Prop :=
  ∃ (i : Fin 3) (c : ℂ) (Z : ℂ → ℂ), ‖c‖ = 1 ∧ AnalyticAt ℂ Z 0 ∧
    F =ᶠ[𝓝 0] fun z =>
      c * Bolza.Mirror.Q.component (fun n => (Z z)^n) i.val * (deriv Z z)^2 / 4

theorem PolynomialGerm.analytic {F : ℂ → ℂ} (h : PolynomialGerm F) : AnalyticAt ℂ F 0 := by
  obtain ⟨i,c,Z,_,a,e⟩ := h
  have m := (QCenter.analytic_polynomial i.val (Z 0)).comp' a
  apply AnalyticAt.congr _ e.symm
  simp only [div_eq_mul_inv]
  exact ((analyticAt_const.fun_mul m).fun_mul (a.deriv.fun_pow 2)).fun_mul analyticAt_const

theorem of_cutoffJet {D G : ℝ} {s : Side D G} {a : ℂ → ℝ}
    (h : AtJet a (cutoffJet s)) : Cut (dilate a) :=
  dilate_cut h (Radial.raw _ s.near).1 (s.cutoff.trans (Radial.raw _ s.near).2.1)

theorem overlap_of_placement {t : Family} (s : Pieces t) {P U V : ℂ → ℂ}
    (p : PolynomialGerm P) (u : PolynomialGerm U) (v : PolynomialGerm V)
    (d : Aligned (P 0) (U 0)) (e : Aligned (P 0) (V 0)) :
    Overlap P U V (dilate s.A) (dilate s.B) :=
  ⟨of_cutoffJet s.cutoffA,of_cutoffJet s.cutoffB,p.analytic.differentiableAt,
    u.analytic.differentiableAt,v.analytic.differentiableAt,d.close,e.close⟩

/-- The gluing identity concerns germs. The lowering derivative of
the blended germ is computed in the proof. -/
def PolynomialPatch (raw glue residual : ℂ) : Prop :=
  ∃ (t : Family) (s : Pieces t) (P U V F : ℂ → ℂ),
    PolynomialGerm P ∧ PolynomialGerm U ∧ PolynomialGerm V ∧
    Aligned (P 0) (U 0) ∧ Aligned (P 0) (V 0) ∧
    raw = star (P 0) ∧ glue = star (F 0) ∧ residual = lower F ∧
    F =ᶠ[𝓝 0] blend P U V (dilate s.A) (dilate s.B)

theorem PolynomialPatch.patch {raw glue residual : ℂ} (h : PolynomialPatch raw glue residual) :
    Weight.Patch raw glue residual := by
  obtain ⟨t,s,P,U,V,F,p,u,v,d,e,rfl,rfl,rfl,k⟩ := h
  refine ⟨P,U,V,dilate s.A,dilate s.B,overlap_of_placement s p u v d e,rfl,
    congrArg star k.eq_of_nhds,?_⟩
  unfold lower
  rw [k.fderiv_eq]

theorem PolynomialPatch.bounds {raw glue residual : ℂ} (h : PolynomialPatch raw glue residual) :
    ‖glue-raw‖ ≤ 0.00000000001 ∧ ‖residual‖ ≤ 32 * 0.00000000001 :=
  ⟨h.patch.bounds.1,h.patch.sharp⟩

#print axioms PolynomialGerm.analytic
#print axioms of_cutoffJet
#print axioms overlap_of_placement
#print axioms PolynomialPatch.patch
#print axioms PolynomialPatch.bounds
end
end Bolza.Quasi.Weight
