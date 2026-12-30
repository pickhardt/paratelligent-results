import NextMatrix

/-! # Four additive periods for the regular octagon

A local primitive changes by a locally constant amount under each side
pairing. Connectedness of the disk makes each increment constant. The
second four pairings invert the first four, so vanishing of the first
four increments suffices for descent through the entire orbit relation.
-/
namespace Bolza.Geo
open Quasi.Mirrors.Oct Metric Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {X : Type} {f : ℂ → X}

theorem pairing_mem (j : Fin 8) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    pairing j z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right] at hz ⊢
  rw [pairing_eq]
  exact move_small _ hz

theorem pairing_analytic (j : Fin 8) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    AnalyticAt ℂ (pairing j) z := by
  rw [mem_ball,dist_zero_right] at hz
  rw [show pairing j = move (-j) from funext (pairing_eq j)]
  exact (analyticAt_id.add analyticAt_const).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (move_den _ hz)

theorem pairing_cont (j : Fin 8) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ContinuousAt (pairing j) z := (pairing_analytic j hz).continuousAt

theorem pairing_fiber (s : Presentation f) (j : Fin 8) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    f (pairing j z) = f z := by
  have hw := pairing_mem j hz
  rw [mem_ball,dist_zero_right] at hz hw
  exact ((s _ _ hz hw).mpr ⟨[j],rfl⟩).symm

theorem disk_constant (G : ℂ → ℂ)
    (h : ∀ x ∈ ball (0:ℂ) 1, ∀ᶠ z in 𝓝 x, G z = G x)
    {x y : ℂ} (hx : x ∈ ball (0:ℂ) 1) (hy : y ∈ ball (0:ℂ) 1) : G x = G y := by
  refine (convex_ball (0:ℂ) 1).isPreconnected.induction₂ (fun a b => G a = G b)
    (fun z hz => ?_) (fun _ _ _ _ _ _ e k => e.trans k) (fun _ _ _ _ e => e.symm) hx hy
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h z hz)] with a ha
  exact ha.symm

theorem pairing_inverse (j : Fin 8) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    pairing j (pairing (j+4) z) = z := by
  rw [mem_ball,dist_zero_right] at hz
  rw [pairing_eq,pairing_eq]
  have e : -(j+4) + 4 = -j := by abel
  exact e ▸ move_undo (-(j+4)) hz

theorem deck_four (s : Presentation f) (G : ℂ → ℂ)
    (h : ∀ j : Fin 8, ∀ x ∈ ball (0:ℂ) 1, ∀ᶠ z in 𝓝 x,
      G (pairing j z) - G z = G (pairing j x) - G x)
    (hz : ∀ j : Fin 4, G (pairing (Fin.castLE (by decide : 4 ≤ 8) j) 0) = G 0) :
    ∀ z ∈ ball (0:ℂ) 1, ∀ w ∈ ball (0:ℂ) 1, f z = f w → G z = G w := by
  have first (j : Fin 8) (hj : j.val < 4) {x : ℂ} (hx : x ∈ ball (0:ℂ) 1) :
      G (pairing j x) = G x := by
    have a := disk_constant (fun t => G (pairing j t) - G t) (h j)
      hx (mem_ball_self one_pos)
    have e : G (pairing j 0) = G 0 := hz ⟨j.val,hj⟩
    exact sub_eq_zero.mp (a.trans (sub_eq_zero.mpr e))
  have step (j : Fin 8) {x : ℂ} (hx : x ∈ ball (0:ℂ) 1) : G (pairing j x) = G x := by
    by_cases hj : j.val < 4
    · exact first j hj hx
    let k : Fin 8 := ⟨j.val - 4,by omega⟩
    have hk : k.val < 4 := by show j.val - 4 < 4; omega
    have e : j = k + 4 := by
      apply Fin.ext
      rw [Fin.val_add]
      change j.val = (j.val - 4 + 4) % 8
      omega
    rw [e]
    have eq := first k hk (pairing_mem (k+4) hx)
    rwa [pairing_inverse k hx,eq_comm] at eq
  intro z h₁ w h₂ eq
  rw [mem_ball,dist_zero_right] at h₁ h₂
  obtain ⟨l,rfl⟩ := (s z w h₁ h₂).mp eq
  clear eq h₂
  induction l with
  | nil => rfl
  | cons j l ih =>
    have small : product l z ∈ ball (0:ℂ) 1 := by
      rw [product_eq,mem_ball,dist_zero_right]
      exact path_small _ h₁
    rw [product,step j small,ih]

#print axioms pairing_mem
#print axioms pairing_analytic
#print axioms pairing_cont
#print axioms pairing_fiber
#print axioms disk_constant
#print axioms pairing_inverse
#print axioms deck_four
end
end Bolza.Geo
