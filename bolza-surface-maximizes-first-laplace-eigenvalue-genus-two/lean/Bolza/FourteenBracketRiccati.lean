import FourteenBracket
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.LinearCombination

/-! The cleared Riccati equation and the triangular expansion of the ordinary
jets through degree five. Here L = P Γ = P Z″ / Z′. -/
namespace Bolza.Bracket
noncomputable section
open Filter Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

variable (p : Quintic) (L f : ℂ → ℂ) {x : ℂ}

def Riccati (x : ℂ) : Prop := ∀ᶠ z in 𝓝 x,
  DifferentiableAt ℂ L z ∧ p.eval z * deriv L z =
    p1 p z * L z + kernel p z + L z ^ 2 / 2

/-- Cleared derivatives of the coefficient f/y in the given coordinate. -/
def ordinary : ℕ → ℂ → ℂ
  | 0 => f
  | r+1 => fun z =>
    p.eval z * deriv (ordinary r) z -
      (((r:ℂ)+1/2)*p1 p z + (r+1)*L z) * ordinary r z

theorem all_jet (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (jet p f n) x := by
  have t : AnalyticAt ℂ (fun z : ℂ => z) x := analyticAt_id
  have C (c : ℂ) : AnalyticAt ℂ (fun _ : ℂ => c) x := analyticAt_const
  have P : AnalyticAt ℂ p.eval x :=
    ((((t.fun_pow 5).fun_add ((C p.b).fun_mul (t.fun_pow 3))).fun_add
      ((C p.c).fun_mul (t.fun_pow 2))).fun_add ((C p.d).fun_mul t)).fun_add (C p.e)
  have D : AnalyticAt ℂ (p1 p) x :=
    ((((C 5).fun_mul (t.fun_pow 4)).fun_add ((C (3*p.b)).fun_mul (t.fun_pow 2))).fun_add
      ((C (2*p.c)).fun_mul t)).fun_add (C p.d)
  have E : AnalyticAt ℂ (p2 p) x :=
    (((C 20).fun_mul (t.fun_pow 3)).fun_add ((C (6*p.b)).fun_mul t)).fun_add (C (2*p.c))
  have Q : AnalyticAt ℂ (q p) x :=
    (((C p.σ).fun_mul (t.fun_pow 2)).fun_add ((C p.τ).fun_mul t)).fun_add (C p.υ)
  have K : AnalyticAt ℂ (kernel p) x :=
    ((C (3/8)).fun_mul ((D.fun_pow 2).fun_sub (((C (6/5)).fun_mul E).fun_mul P))).fun_add (Q.fun_mul P)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [jet]; exact hf
    | succ n =>
      have A := ih n (by omega)
      have B := ih (n-1) (by omega)
      rw [jet]
      exact ((P.fun_mul A.deriv).fun_sub (((C _).fun_mul D).fun_mul A)).fun_sub
        (((C _).fun_mul K).fun_mul B)

theorem jet_ode (r : ℕ) (z : ℂ) :
    jet p f (r+1) z =
      p.eval z * deriv (jet p f r) z - ((r:ℂ)+1/2)*p1 p z*jet p f r z -
        ((r:ℂ)*(r+1)/2)*kernel p z*jet p f (r-1) z := by rw [jet]

theorem ord_one (z : ℂ) :
    ordinary p L f 1 z = jet p f 1 z - L z * jet p f 0 z := by
  norm_num [ordinary, jet]
  ring

theorem ord_two (hf : AnalyticAt ℂ f x) (h : Riccati p L x) :
    ordinary p L f 2 x = jet p f 2 x +
      (-3:ℂ) * (L x ^ 1 * jet p f 1 x) +
      (3/2:ℂ) * (L x ^ 2 * jet p f 0 x) := by
  have e : ordinary p L f 1 =ᶠ[𝓝 x] (fun z => jet p f 1 z - L z * jet p f 0 z) := by
    exact Eventually.of_forall (ord_one p L f)
  have T (k : ℕ) := (all_jet p f hf k).differentiableAt.hasDerivAt
  have D := h.self_of_nhds.1.hasDerivAt
  have R := h.self_of_nhds.2
  have v := ((T 1).sub (D.mul (T 0))).congr_of_eventuallyEq e
  rw [ordinary]
  simp only [e.self_of_nhds,v.deriv]
  have H0 := jet_ode p f 0 x
  have H1 := jet_ode p f 1 x
  norm_num at H0 H1 ⊢
  linear_combination (-(1:ℂ) * L x ^ 0) * H1 +
    (-(-1:ℂ) * L x ^ 1) * H0 +
    ((-1:ℂ) * 1 * L x ^ 0 * jet p f 0 x) * R

theorem ord_three (hf : AnalyticAt ℂ f x) (h : Riccati p L x) :
    ordinary p L f 3 x = jet p f 3 x +
      (-6:ℂ) * (L x ^ 1 * jet p f 2 x) +
      (9:ℂ) * (L x ^ 2 * jet p f 1 x) +
      (-3:ℂ) * (L x ^ 3 * jet p f 0 x) := by
  have e : ordinary p L f 2 =ᶠ[𝓝 x] (fun z => jet p f 2 z +
      (-3:ℂ) * (L z ^ 1 * jet p f 1 z) +
      (3/2:ℂ) * (L z ^ 2 * jet p f 0 z)) := by
    filter_upwards [hf.eventually_analyticAt,eventually_eventually_nhds.mpr h] with z hz he
    exact ord_two p L f hz he
  have T (k : ℕ) := (all_jet p f hf k).differentiableAt.hasDerivAt
  have D := h.self_of_nhds.1.hasDerivAt
  have R := h.self_of_nhds.2
  have v := (((T 2).add (((D.pow 1).mul (T 1)).const_mul (-3:ℂ))).add (((D.pow 2).mul (T 0)).const_mul (3/2:ℂ))).congr_of_eventuallyEq e
  rw [ordinary]
  simp only [e.self_of_nhds,v.deriv]
  have H0 := jet_ode p f 0 x
  have H1 := jet_ode p f 1 x
  have H2 := jet_ode p f 2 x
  norm_num at H0 H1 H2 ⊢
  linear_combination (-(1:ℂ) * L x ^ 0) * H2 +
    (-(-3:ℂ) * L x ^ 1) * H1 +
    (-(3/2:ℂ) * L x ^ 2) * H0 +
    ((-3:ℂ) * 1 * L x ^ 0 * jet p f 1 x) * R +
    ((3/2:ℂ) * 2 * L x ^ 1 * jet p f 0 x) * R

theorem ord_four (hf : AnalyticAt ℂ f x) (h : Riccati p L x) :
    ordinary p L f 4 x = jet p f 4 x +
      (-10:ℂ) * (L x ^ 1 * jet p f 3 x) +
      (30:ℂ) * (L x ^ 2 * jet p f 2 x) +
      (-30:ℂ) * (L x ^ 3 * jet p f 1 x) +
      (15/2:ℂ) * (L x ^ 4 * jet p f 0 x) := by
  have e : ordinary p L f 3 =ᶠ[𝓝 x] (fun z => jet p f 3 z +
      (-6:ℂ) * (L z ^ 1 * jet p f 2 z) +
      (9:ℂ) * (L z ^ 2 * jet p f 1 z) +
      (-3:ℂ) * (L z ^ 3 * jet p f 0 z)) := by
    filter_upwards [hf.eventually_analyticAt,eventually_eventually_nhds.mpr h] with z hz he
    exact ord_three p L f hz he
  have T (k : ℕ) := (all_jet p f hf k).differentiableAt.hasDerivAt
  have D := h.self_of_nhds.1.hasDerivAt
  have R := h.self_of_nhds.2
  have v := ((((T 3).add (((D.pow 1).mul (T 2)).const_mul (-6:ℂ))).add (((D.pow 2).mul (T 1)).const_mul (9:ℂ))).add (((D.pow 3).mul (T 0)).const_mul (-3:ℂ))).congr_of_eventuallyEq e
  rw [ordinary]
  simp only [e.self_of_nhds,v.deriv]
  have H0 := jet_ode p f 0 x
  have H1 := jet_ode p f 1 x
  have H2 := jet_ode p f 2 x
  have H3 := jet_ode p f 3 x
  norm_num at H0 H1 H2 H3 ⊢
  linear_combination (-(1:ℂ) * L x ^ 0) * H3 +
    (-(-6:ℂ) * L x ^ 1) * H2 +
    (-(9:ℂ) * L x ^ 2) * H1 +
    (-(-3:ℂ) * L x ^ 3) * H0 +
    ((-6:ℂ) * 1 * L x ^ 0 * jet p f 2 x) * R +
    ((9:ℂ) * 2 * L x ^ 1 * jet p f 1 x) * R +
    ((-3:ℂ) * 3 * L x ^ 2 * jet p f 0 x) * R

theorem ord_five (hf : AnalyticAt ℂ f x) (h : Riccati p L x) :
    ordinary p L f 5 x = jet p f 5 x +
      (-15:ℂ) * (L x ^ 1 * jet p f 4 x) +
      (75:ℂ) * (L x ^ 2 * jet p f 3 x) +
      (-150:ℂ) * (L x ^ 3 * jet p f 2 x) +
      (225/2:ℂ) * (L x ^ 4 * jet p f 1 x) +
      (-45/2:ℂ) * (L x ^ 5 * jet p f 0 x) := by
  have e : ordinary p L f 4 =ᶠ[𝓝 x] (fun z => jet p f 4 z +
      (-10:ℂ) * (L z ^ 1 * jet p f 3 z) +
      (30:ℂ) * (L z ^ 2 * jet p f 2 z) +
      (-30:ℂ) * (L z ^ 3 * jet p f 1 z) +
      (15/2:ℂ) * (L z ^ 4 * jet p f 0 z)) := by
    filter_upwards [hf.eventually_analyticAt,eventually_eventually_nhds.mpr h] with z hz he
    exact ord_four p L f hz he
  have T (k : ℕ) := (all_jet p f hf k).differentiableAt.hasDerivAt
  have D := h.self_of_nhds.1.hasDerivAt
  have R := h.self_of_nhds.2
  have v := (((((T 4).add (((D.pow 1).mul (T 3)).const_mul (-10:ℂ))).add (((D.pow 2).mul (T 2)).const_mul (30:ℂ))).add (((D.pow 3).mul (T 1)).const_mul (-30:ℂ))).add (((D.pow 4).mul (T 0)).const_mul (15/2:ℂ))).congr_of_eventuallyEq e
  rw [ordinary]
  simp only [e.self_of_nhds,v.deriv]
  have H0 := jet_ode p f 0 x
  have H1 := jet_ode p f 1 x
  have H2 := jet_ode p f 2 x
  have H3 := jet_ode p f 3 x
  have H4 := jet_ode p f 4 x
  norm_num at H0 H1 H2 H3 H4 ⊢
  linear_combination (-(1:ℂ) * L x ^ 0) * H4 +
    (-(-10:ℂ) * L x ^ 1) * H3 +
    (-(30:ℂ) * L x ^ 2) * H2 +
    (-(-30:ℂ) * L x ^ 3) * H1 +
    (-(15/2:ℂ) * L x ^ 4) * H0 +
    ((-10:ℂ) * 1 * L x ^ 0 * jet p f 3 x) * R +
    ((30:ℂ) * 2 * L x ^ 1 * jet p f 2 x) * R +
    ((-30:ℂ) * 3 * L x ^ 2 * jet p f 1 x) * R +
    ((15/2:ℂ) * 4 * L x ^ 3 * jet p f 0 x) * R

#print axioms ord_three
#print axioms ord_five
end
end Bolza.Bracket
