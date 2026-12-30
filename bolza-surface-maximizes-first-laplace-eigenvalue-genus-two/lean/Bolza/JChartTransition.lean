import JBasic

/-! # Recentring a weighted field

The power of the transition derivative in the local coefficient contributes
the connection term when differentiated in the holomorphic direction. It
contributes nothing in the conjugate direction. We only need the first
derivative of the field in the new chart, evaluated at its center.
-/
namespace Bolza.Crossing.DiskOps
open Poincare Poincare.Center Complex Metric Filter Topology Tube
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
variable {z r : ℂ}

theorem localF_change (n : ℕ) (f : X → ℂ) (x : X) {w : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    localF c n f x w = deriv (transition c x z) w ^ n *
      localF c n f (p x z) (transition c x z w) := by
  rw [localF,localF,transition_chain c x hz hw,change c x hz hw,mul_pow]
  ring

private theorem weight_deriv (n : ℕ) (h : z ∈ ball (0:ℂ) 1) (r : ℂ) :
    HasDerivAt (fun w => deriv (Tube.shift z r) w ^ n)
      ((n:ℂ) * connection z * deriv (Tube.shift z r) z ^ n) z := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [pow_succ]
    convert ih.mul (shift_two h r) using 1
    push_cast
    ring

private theorem weighted_change {f g : ℂ → ℂ} (n : ℕ)
    (h : z ∈ ball (0:ℂ) 1) (hg : DifferentiableAt ℝ g 0)
    (k : f =ᶠ[𝓝 z] fun w => deriv (Tube.shift z r) w ^ n * g (Tube.shift z r w)) :
    raiseLocal n f z = deriv (Tube.shift z r) z ^ (n+1) * D (-I) g 0 ∧
    D I f z = deriv (Tube.shift z r) z ^ n * (conj (deriv (Tube.shift z r) z) * D I g 0) := by
  let u := Tube.shift z r
  let d (w : ℂ) := deriv u w ^ n
  have a : u z = 0 := shift_zero _ _
  have j : DifferentiableAt ℝ g (u z) := a.symm ▸ hg
  have t : DifferentiableAt ℂ u z := shift_diff h _
  have l : HasDerivAt d ((n:ℂ) * connection z * deriv u z ^ n) z := weight_deriv n h r
  have m := l.differentiableAt
  have b (v : ℂ) : D v f z = D v (fun w => d w * (g ∘ u) w) z := by
    unfold D
    rw [k.fderiv_eq]
    rfl
  have q : f z = deriv u z ^ n * g (u z) := k.self_of_nhds
  have e := j.comp z (t.restrictScalars ℝ)
  constructor
  · rw [raiseLocal,q,b (-I),D_mul (-I) (m.restrictScalars ℝ) e,chain_hol t j,
      hol_hol m,l.deriv,Function.comp_apply,a]
    change _ = deriv u z ^ (n+1) * D (-I) g 0
    unfold d
    rw [pow_succ]
    ring
  · rw [b I,D_mul I (m.restrictScalars ℝ) e,chain_bar t j,bar_hol m,a,mul_zero,add_zero]

variable {c} {f : X → ℂ} {n : ℕ}

private theorem Reg.recenter (h : Reg c 1 n f) (x : X) (hz : z ∈ ball (0:ℂ) 1) :
    raiseLocal n (localF c n f x) z = localF c (n+1) (R c n f) x z ∧
    D I (localF c n f x) z = deriv (transition c x z) z ^ n *
      (conj (deriv (transition c x z) z) * D I (localF c n f (p x z)) 0) := by
  apply weighted_change (r:=phase c x z) (g:=localF c n f (p x z)) n hz
    ((h _).differentiableAt le_rfl)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact localF_change c n f x hz hw

theorem Reg.raise_chart (h : Reg c 1 n f) (x : X) :
    localF c (n+1) (R c n f) x =ᶠ[𝓝 (0:ℂ)] raiseLocal n (localF c n f x) := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  exact (h.recenter x hz).1.symm

theorem Reg.lower_chart (h : Reg c 1 (n+1) f) (x : X) :
    localF c n (L c (n+1) f) x =ᶠ[𝓝 (0:ℂ)] lowerLocal (localF c (n+1) f x) := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  have s : gap z ^ 2 * deriv (transition c x z) z * conj (deriv (transition c x z) z) = 1 := by
    have m : metricInv z * deriv (transition c x z) z * conj (deriv (transition c x z) z) =
        metricInv 0 := shift_metric hz (unit c x hz)
    rw [metricInv,metricInv,show gap 0 = 1 by simp [gap]] at m
    linear_combination 4 * m
  rw [lowerLocal,(h.recenter x hz).2,pow_succ,localF,L]
  linear_combination deriv (transition c x z) z ^ n * D I (localF c (n+1) f (p x z)) 0 * s

#print axioms Reg.raise_chart
#print axioms Reg.lower_chart
end
end Bolza.Crossing.DiskOps
