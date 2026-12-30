import NextInverseBase
import NextMid

/-! # The inverse branch in midpoint coordinates

Choose the orthogonal frame at the translated center using the change of
disk coordinates. Surjectivity of the original disk shift then identifies
the branch pointwise with the midpoint coordinate of an actual lift. -/
namespace Bolza.Quasi.Mirrors
open Filter Topology Metric Lens
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000

private theorem turn_at {b u v : ℂ} (hb : ‖b‖ < 1) (hu : ‖u‖ < 1)
    (e : (u-b)/(1-star b*u) = v/2) : DiskMap.turn b 1 v = u := by
  have mb : b ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  have mu : u ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  have neg : -b ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right,norm_neg]
  have f := Tube.shift_denom neg (Tube.shift_ball mb (norm_one (α:=ℂ)) mu)
  rw [Tube.shift,one_mul,e,star_neg,neg_mul,sub_neg_eq_add,add_comm] at f
  have h := (div_eq_iff (Tube.shift_denom mb mu)).mp e
  rw [DiskMap.turn, mul_assoc (star b),show (1:ℂ)/2*v = v/2 by ring,div_eq_iff f]
  linear_combination -h

theorem LocalAction.mid_germ_lift {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {g : X → X} (a : LocalAction p g) (centered : Tube.Centered p) (o : X) (z : ℂ)
    (hz : ‖z‖ < 1) :
    ∃ W : ℂ → ℂ, Nonempty (Lens.DiskMap W (mid z)) ∧ ∀ᶠ w in 𝓝 (0:ℂ),
      ∃ u : ℂ, ‖u‖ < 1 ∧ W w = mid u ∧
        g (p o u) = Tube.scaled p (g (p o z)) w := by
  have mz : z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  obtain ⟨r,hr,move⟩ := centered.move o z mz
  obtain ⟨t,ht,tr⟩ := mid_shift hz
  obtain ⟨A,sc⟩ := a.scaled (p o z)
  let U := A.symm.trans (rotate r hr).symm
  let B := U.trans (rotate t ht)
  have cancel (w : ℂ) : r * U w = A.symm w := (rotate r hr).apply_symm_apply (A.symm w)
  refine ⟨DiskMap.turn (mid z) 1 ∘ B,
    ⟨(DiskMap.centered (mid z) 1 norm_one).reframe B⟩,?_⟩
  have inv : Tendsto A.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using A.symm.continuous.tendsto 0
  filter_upwards [inv.eventually sc,ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 2)]
    with w act hw
  have small : U w/2 ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,norm_div,U.norm_map,Complex.norm_ofNat]
    rw [mem_ball,dist_zero_right] at hw
    linarith only [hw]
  obtain ⟨u,mu,du⟩ := (Tube.shift_bij mz (norm_one (α:=ℂ))).surjOn small
  have hu : ‖u‖ < 1 := by rwa [mem_ball,dist_zero_right] at mu
  rw [Tube.shift,one_mul] at du
  refine ⟨u,hu,?_,?_⟩
  · apply turn_at (mid_inside hz) (mid_inside hu)
    rw [tr u hu,du,← mul_div_assoc]
    rfl
  · rw [← move _ mu,du,← mul_div_assoc,cancel]
    exact act.trans (congrArg (Tube.scaled p (g (p o z))) (A.apply_symm_apply w))

theorem LocalAction.mid_germ {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {g : X → X} (a : LocalAction p g) (centered : Tube.Centered p) (o : X) (z : ℂ)
    (hz : ‖z‖ < 1) :
    ∃ W : ℂ → ℂ, Nonempty (Lens.DiskMap W (mid z)) ∧ ∀ᶠ w in 𝓝 (0:ℂ),
      g (p o (Mirror.mobius (W w))) = Tube.scaled p (g (p o z)) w ∧
      ‖Mirror.mobius (W w)‖ < 1 ∧ ‖W w‖ < 1 := by
  obtain ⟨W,d,h⟩ := a.mid_germ_lift centered o z hz
  refine ⟨W,d,?_⟩
  filter_upwards [h] with w hw
  obtain ⟨u,hu,e,b⟩ := hw
  rw [e,mobius_mid hu]
  exact ⟨b,hu,mid_inside hu⟩

#print axioms LocalAction.mid_germ_lift
#print axioms LocalAction.mid_germ
end
end Bolza.Quasi.Mirrors
