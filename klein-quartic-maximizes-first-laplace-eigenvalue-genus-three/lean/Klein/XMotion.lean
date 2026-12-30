import XRun

/-! # Rigidity and local constancy of the deck transformation
A disk motion is determined by one value and a nonzero tangent.
To compare two continuous lifts, choose their deck transformation at
the center. Nearby, its image and the second lift are closer than
the displacement of any nonidentity element of the kernel. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Hurwitz
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 38000
open private right_inverse from XTransfer

private theorem close_eq {u v : ℂ} (h : ‖u‖ < 1) (j : ‖v‖ < 1)
    (e : Related gamma u v) (l : ‖u-v‖^2 < (1-‖u‖^2)*(1-‖v‖^2)) : u = v := by
  obtain ⟨f,hf,rfl⟩ := e
  by_contra ne
  have hn : f.origin ≠ 0 ∨ f.phase ≠ 1 := by
    by_contra! a
    exact ne (by simp [Motion.atZ,a.1,a.2])
  have tr := lower eta_spec.1 eta_spec.2 hf hn
  have lo : 5 ≤ 2+3*eta+eta^2 := by linarith only [eta_spec.2,sq_nonneg eta]
  have high : 1 ≤ f.halfTraceSq - 1 := by
    linarith only [tr,pow_le_pow_left₀ (by norm_num) lo 2]
  have a : 0 ≤ 1-‖u‖^2 := by nlinarith only [h,norm_nonneg u]
  have b : 0 ≤ 1-‖f.atZ u‖^2 := by nlinarith only [j,norm_nonneg (f.atZ u)]
  have s := (mul_le_mul_of_nonneg_right high (mul_nonneg a b)).trans (f.trace_displacement h)
  rw [one_mul] at s
  exact not_le.mpr l s

theorem local_deck {α : Type} [TopologicalSpace α] {x : α} {f g : α → ℂ}
    (a : ContinuousAt f x) (b : ContinuousAt g x) (h : ‖f x‖ < 1) (j : ‖g x‖ < 1)
    (e : ∀ᶠ z in 𝓝 x, Related gamma (f z) (g z)) :
    ∃ k ∈ gamma, ∀ᶠ z in 𝓝 x, k.atZ (f z) = g z := by
  obtain ⟨k,hk,q⟩ := e.self_of_nhds
  let u := k.atZ ∘ f
  have c : ContinuousAt u x := (k.jac h).continuousAt.comp a
  have eq : u x = g x := q
  have r : 0 < 1-‖g x‖^2 := by nlinarith only [j,norm_nonneg (g x)]
  have m : ContinuousAt (fun z => (1-‖u z‖^2)*(1-‖g z‖^2) - ‖u z-g z‖^2) x :=
    ((continuousAt_const.sub (c.norm.pow 2)).mul
      (continuousAt_const.sub (b.norm.pow 2))).sub ((c.sub b).norm.pow 2)
  have p : 0 < (1-‖u x‖^2)*(1-‖g x‖^2) - ‖u x-g x‖^2 := by
    simpa [eq] using mul_pos r r
  refine ⟨k,hk,?_⟩
  filter_upwards [e,a.norm.eventually (gt_mem_nhds h),b.norm.eventually (gt_mem_nhds j),
    m.eventually (lt_mem_nhds p)] with z ez hz jz lz
  have t := k.maps hz
  exact close_eq t jz (orbit_trans t (orbit_symm hz ⟨k,hk,rfl⟩) ez) (sub_pos.mp lz)

private theorem motion_at_zero (p q : Motion) (e : p.origin = q.origin)
    (d : _root_.deriv p.atZ 0 = _root_.deriv q.atZ 0) : p = q := by
  rw [p.center_deriv.deriv,q.center_deriv.deriv,e] at d
  have r : (1:ℂ) - (‖q.origin‖^2:ℝ) ≠ 0 := by exact_mod_cast q.gap.ne'
  have t := mul_right_cancel₀ r d
  cases p
  cases q
  congr

private theorem motion_germ (p q : Motion) (e : p.atZ =ᶠ[𝓝 0] q.atZ) : p = q := by
  apply motion_at_zero p q _ e.deriv_eq
  rw [←p.zero,←q.zero]
  exact e.self_of_nhds

private theorem centered_derivative (p t : Motion) :
    _root_.deriv (p.comp t).atZ 0 = _root_.deriv p.atZ t.origin * _root_.deriv t.atZ 0 := by
  have e : (p.comp t).atZ =ᶠ[𝓝 0] p.atZ ∘ t.atZ := by
    filter_upwards [continuousAt_id.norm.eventually
      (gt_mem_nhds (by simp : ‖id (0:ℂ)‖ < 1))] with u hu
    exact p.comp_apply t hu
  rw [e.deriv_eq,deriv_comp_of_eq 0 (p.jac t.inside).differentiableAt
    t.center_deriv.differentiableAt t.zero,t.zero]

private theorem tangent (p : Motion) {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    fderiv ℝ p.atZ z v = v * _root_.deriv p.atZ z := by
  rw [((p.jac hz).hasFDerivAt.restrictScalars ℝ).fderiv,(p.jac hz).deriv]
  rfl

theorem motion_eq (p q : Motion) {z : ℂ} (hz : ‖z‖ < 1) (e : p.atZ z = q.atZ z)
    {v : ℂ} (hv : v ≠ 0) (d : fderiv ℝ p.atZ z v = fderiv ℝ q.atZ z v) : p = q := by
  rw [tangent p hz,tangent q hz] at d
  have k := mul_left_cancel₀ hv d
  let t : Motion := ⟨z,1,hz,norm_one⟩
  have eq : p.comp t = q.comp t := by
    apply motion_at_zero _ _ e
    rw [centered_derivative,centered_derivative,show t.origin = z from rfl,k]
  obtain ⟨u,hu⟩ := right_inverse t
  apply motion_germ
  filter_upwards [continuousAt_id.norm.eventually
    (gt_mem_nhds (by simp : ‖id (0:ℂ)‖ < 1))] with w hw
  change ‖w‖ < 1 at hw
  have a := congrArg (fun m : Motion => m.atZ (u.atZ w)) eq
  change (p.comp t).atZ (u.atZ w) = (q.comp t).atZ (u.atZ w) at a
  rw [p.comp_apply t (u.maps hw),q.comp_apply t (u.maps hw),hu _ hw] at a
  exact a

theorem overlap (p q : Motion) {x : ℂ} (hx : ‖x‖ < 1)
    (e : ∀ᶠ z in 𝓝 x, Related gamma (p.atZ z) (q.atZ z)) : ∃ k ∈ gamma, k.comp p = q := by
  obtain ⟨k,hk,u⟩ := local_deck (p.jac hx).continuousAt (q.jac hx).continuousAt
    (p.maps hx) (q.maps hx) e
  have eq : (k.comp p).atZ =ᶠ[𝓝 x] q.atZ := by
    filter_upwards [u,continuousAt_id.norm.eventually (gt_mem_nhds hx)] with z hz h
    exact (k.comp_apply p h).trans hz
  refine ⟨k,hk,motion_eq _ _ hx eq.self_of_nhds one_ne_zero ?_⟩
  rw [eq.fderiv_eq]

#print axioms local_deck
#print axioms motion_eq
#print axioms overlap
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
