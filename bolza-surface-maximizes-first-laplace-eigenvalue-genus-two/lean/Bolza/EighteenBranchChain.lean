import EighteenBranch
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.LinearCombination

/-! # Schwarzian chain rule for coordinate germs -/
namespace Bolza.Projective
open Filter Topology
noncomputable section
set_option maxHeartbeats 2500000

def connection (Z : ℂ → ℂ) (t : ℂ) := deriv (deriv Z) t / deriv Z t

def schwarz (Z : ℂ → ℂ) (t : ℂ) :=
  deriv (connection Z) t - (connection Z t)^2/2

theorem connection_analytic {Z : ℂ → ℂ} {t : ℂ}
    (h : AnalyticAt ℂ Z t) (n : deriv Z t ≠ 0) : AnalyticAt ℂ (connection Z) t :=
  h.deriv.deriv.div h.deriv n

theorem schwarz_cont {Z : ℂ → ℂ} {t : ℂ}
    (h : AnalyticAt ℂ Z t) (n : deriv Z t ≠ 0) : ContinuousAt (schwarz Z) t := by
  have k := connection_analytic h n
  exact k.deriv.continuousAt.sub ((k.continuousAt.pow 2).div_const _)

theorem connection_change {Z z x : ℂ → ℂ} {t : ℂ}
    (e : Z =ᶠ[𝓝 t] z ∘ x) (az : AnalyticAt ℂ z (x t)) (ax : AnalyticAt ℂ x t)
    (nz : deriv z (x t) ≠ 0) (nx : deriv x t ≠ 0) :
    connection Z t = connection x t + connection z (x t) * deriv x t := by
  have u : deriv Z =ᶠ[𝓝 t] (fun s => deriv z (x s) * deriv x s) := by
    filter_upwards [eventually_eventually_nhds.mpr e, ax.eventually_analyticAt,
      ax.continuousAt.eventually az.eventually_analyticAt] with s h a b
    have k : Z =ᶠ[𝓝 s] z ∘ x := h
    exact k.deriv_eq.trans
      (b.differentiableAt.hasDerivAt.comp s a.differentiableAt.hasDerivAt).deriv
  have d := (az.deriv.differentiableAt.hasDerivAt.comp t ax.differentiableAt.hasDerivAt).mul
    ax.deriv.differentiableAt.hasDerivAt
  unfold connection
  rw [u.deriv_eq.trans d.deriv,u.eq_of_nhds]
  field_simp
  ring

theorem schwarz_change {Z z x : ℂ → ℂ} {t : ℂ}
    (e : Z =ᶠ[𝓝 t] z ∘ x) (az : AnalyticAt ℂ z (x t)) (ax : AnalyticAt ℂ x t)
    (nz : deriv z (x t) ≠ 0) (nx : deriv x t ≠ 0) :
    schwarz Z t = schwarz x t + schwarz z (x t) * (deriv x t)^2 := by
  have u : connection Z =ᶠ[𝓝 t]
      (fun s => connection x s + connection z (x s) * deriv x s) := by
    filter_upwards [eventually_eventually_nhds.mpr e, ax.eventually_analyticAt,
      ax.continuousAt.eventually az.eventually_analyticAt, ax.deriv.continuousAt.eventually_ne nx,
      ax.continuousAt.eventually (az.deriv.continuousAt.eventually_ne nz)] with s h a b i j
    exact connection_change (t:=s) (x:=x) (z:=z) h b a j i
  have d := (connection_analytic ax nx).differentiableAt.hasDerivAt.add
    (((connection_analytic az nz).differentiableAt.hasDerivAt.comp t
      ax.differentiableAt.hasDerivAt).mul ax.deriv.differentiableAt.hasDerivAt)
  have eq : connection x t * deriv x t = deriv (deriv x) t := div_mul_cancel₀ _ nx
  unfold schwarz
  rw [u.deriv_eq.trans d.deriv,u.eq_of_nhds,← eq, Function.comp_apply]
  ring

/-- A regular uniformizer upstairs and regular local coordinates downstairs
whose pullbacks agree as germs. No singular asymptotics are assumed. -/
def BranchParameter (S x : ℂ → ℂ) : Prop :=
  ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ deriv Z 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ z : ℂ → ℂ, AnalyticAt ℂ z (x t) ∧
      deriv z (x t) ≠ 0 ∧ Z =ᶠ[𝓝 t] z ∘ x ∧ S (x t) = schwarz z (x t)

#print axioms schwarz_change
end
end Bolza.Projective
