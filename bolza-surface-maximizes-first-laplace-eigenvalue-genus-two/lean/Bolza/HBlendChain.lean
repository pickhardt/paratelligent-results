import WStokesForms

/-! # Tensor law for the averaged coefficient

A direct change of center and a two-step change have the same
derivative. Local injectivity suffices since both transitions
send their base point to zero. This gives the tensor law for
the pullback of any coefficient in the moving frame.
-/
namespace Bolza.Poincare.Center
open MeasureTheory Filter Topology Tube Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)

theorem transition_diff (x : X) {z w : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    DifferentiableAt ℂ (transition c x z) w :=
  ((((hasDerivAt_id' w).sub_const z).div
    (((hasDerivAt_id' w).const_mul (star z)).const_sub 1)
    (shift_denom hz hw)).const_mul _).differentiableAt

theorem transition_cocycle (x : X) {z w : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    transition c x w =ᶠ[𝓝 w]
      transition c (p x z) (transition c x z w) ∘ transition c x z := by
  let u := transition c x z
  let v := transition c (p x z) (u w)
  let t := transition c x w
  have hu : u w ∈ ball (0:ℂ) 1 := shift_ball hz (unit c x hz) hw
  have dv : DifferentiableAt ℂ v (u w) := transition_diff c _ hu hu
  have dt : DifferentiableAt ℂ t w := transition_diff c _ hw hw
  have du : DifferentiableAt ℂ u w := transition_diff c _ hz hw
  have zt : t w = 0 := shift_zero _ _
  have zv : (v ∘ u) w = 0 := shift_zero _ _
  obtain ⟨e,h₀,k⟩ := c.op (p x w)
  have inj : Set.InjOn (p (p x w)) e.source := k ▸ e.injOn
  have n := e.open_source.mem_nhds h₀
  have a : ∀ᶠ y in 𝓝 w, t y ∈ e.source :=
    dt.continuousAt.preimage_mem_nhds (by rwa [zt])
  have b : ∀ᶠ y in 𝓝 w, v (u y) ∈ e.source :=
    (dv.comp w du).continuousAt.preimage_mem_nhds (by rwa [zv])
  filter_upwards [a,b,isOpen_ball.mem_nhds hw] with y ht hv hy
  apply inj ht hv
  have uy : u y ∈ ball (0:ℂ) 1 := shift_ball hz (unit c x hz) hy
  have eq := change c (p x z) hu uy
  rw [show p (p x z) (u w) = p x w from change c x hz hw,
    show p (p x z) (u y) = p x y from change c x hz hy] at eq
  exact (change c x hw hy).trans eq.symm

theorem transition_chain (x : X) {z w : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    deriv (transition c x w) w = deriv (transition c (p x z) (transition c x z w))
      (transition c x z w) * deriv (transition c x z) w := by
  have hu : transition c x z w ∈ ball (0:ℂ) 1 := shift_ball hz (unit c x hz) hw
  rw [(transition_cocycle c x hz hw).deriv_eq,deriv_comp w (transition_diff c _ hu hu)
    (transition_diff c _ hz hw)]

theorem transition_at_origin (x : X) : deriv (transition c x 0) 0 = 1 := by
  obtain ⟨e,h₀,k⟩ := c.op x
  have inj : Set.InjOn (p x) e.source := k ▸ e.injOn
  have h : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have a : ∀ᶠ y in 𝓝 (0:ℂ), transition c x 0 y ∈ e.source :=
    (transition_diff c x h h).continuousAt.preimage_mem_nhds
      (by rw [transition,shift_zero]; exact e.open_source.mem_nhds h₀)
  have eq : transition c x 0 =ᶠ[𝓝 0] (fun z : ℂ => z) := by
    filter_upwards [a,e.open_source.mem_nhds h₀,isOpen_ball.mem_nhds h] with y u v hy
    apply inj u v
    have r := change c x h hy
    rwa [c.center] at r
  rw [eq.deriv_eq]
  exact (hasDerivAt_id' (0:ℂ)).deriv

theorem moving_tensor (f : X → ℂ) (n : ℕ) :
    Tensor c n (fun x z => deriv (transition c x z) z ^ n * f (p x z)) := by
  intro x
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [transition_chain c x hz hw,change c x hz hw,mul_pow]
  ring

#print axioms transition_chain
#print axioms moving_tensor
end
end Bolza.Poincare.Center

