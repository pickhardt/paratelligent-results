import UPlace

/-! Each mirror contains a nontrivial arc of the closed triangle.
The two rays accumulate at zero. The circular side is obtained by
applying the involution to the arithmetic imaginary axis. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Column (t₀)
open Filter Topology _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

private theorem arc_path (n : Fin 3) (x : ℂ) (f : ℝ → ℂ) (hf : Tendsto f (𝓝 0) (𝓝 x))
    (p : ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → f r ≠ x ∧ f r ∈ sector ∧ onEdge n (f r)) :
    ∃ᶠ z in 𝓝[≠] x, z ∈ sector ∧ onEdge n z := by
  intro h
  rw [eventually_nhdsWithin_iff] at h
  have a : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hp,hq⟩ := (a.and ((p.and (hf.eventually h)).filter_mono nhdsWithin_le_nhds)).exists
  exact hq (hp hr).1 (hp hr).2

private theorem near_o (g : ℂ → ℝ) (c : Continuous g) (e : g 0 = 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < 1 ∧ 2*g z < Real.sqrt (t eta^2-3)*(1+‖z‖^2) := by
  have op : IsOpen ({z : ℂ | ‖z‖ < 1} ∩
      {z : ℂ | 2*g z < Real.sqrt (t eta^2-3)*(1+‖z‖^2)}) := by
    apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
    apply isOpen_lt <;> fun_prop
  exact op.mem_nhds (by simp [radial_limits.1,e])

private theorem arc_ray (n : Fin 3) (v : ℂ) (nv : v ≠ 0)
    (p : ∀ r : ℝ, 0 < r → 0 ≤ ((r:ℂ)*v).im ∧
      Real.cos t₀*((r:ℂ)*v).im ≤ Real.sin t₀*((r:ℂ)*v).re ∧ onEdge n ((r:ℂ)*v)) :
    ∃ᶠ z in 𝓝[≠] (0:ℂ), z ∈ sector ∧ onEdge n z := by
  have e : Tendsto (fun r : ℝ => (r:ℂ)*v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => (r:ℂ)*v) by fun_prop).tendsto 0
  have a := near_o Complex.re Complex.continuous_re rfl
  refine arc_path n 0 _ e ?_
  filter_upwards [e.eventually a] with r hr pr
  obtain ⟨i,b,c⟩ := p r pr
  exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr pr.ne') nv,⟨hr.1,i,b,hr.2.le⟩,c⟩

private theorem arc_circle :
    ∃ᶠ z in 𝓝[≠] (swap 0), z ∈ sector ∧ onEdge 2 z := by
  let f := fun r : ℝ => (r:ℂ) * Complex.I
  have e : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto 0
  have c := swap_cont.continuousAt (isOpen_ball.mem_nhds (by simp : (0:ℂ) ∈ ball (0:ℂ) 1))
  refine arc_path 2 (swap 0) (swap ∘ f) (c.tendsto.comp e) ?_
  have a := near_o (fun z => z.re + t eta*z.im) (by fun_prop) (by simp)
  filter_upwards [e.eventually a] with r hr pr
  have im : (f r).im = r := by simp [f]
  have re : (f r).re = 0 := by simp [f]
  have s := swap_maps hr.1
  have z : ‖(0:ℂ)‖ < 1 := by simp
  refine ⟨?_,(sector_iff s).mpr ?_,(wall_iff 2 s).mp ?_⟩
  · intro eq
    have h := congrArg swap eq
    rw [Function.comp_apply,swap_involution hr.1,swap_involution z] at h
    rw [h,Complex.zero_im] at im
    exact pr.ne im
  · rw [swap_involution hr.1]
    exact ⟨hr.1,re.ge,pr.le.trans im.ge,hr.2.le⟩
  · rw [swap_involution hr.1]
    change DeckFrame.w2.atZ (f r) = f r
    rw [DeckFrame.wall2]
    apply Complex.ext <;> simp [re]

theorem arc (n : Fin 3) : ∃ x : ℂ, ‖x‖<1 ∧ ∃ᶠ z in 𝓝[≠] x, z ∈ sector ∧ onEdge n z := by
  have s : 0 < Real.sin t₀ := by linarith only [Column.st.1]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
  · refine ⟨0,by simp,arc_ray 0 ⟨Real.cos t₀,Real.sin t₀⟩ ?_ ?_⟩
    · intro e
      exact s.ne' (congrArg Complex.im e)
    · intro r hr
      simp only [onEdge,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
        zero_mul,add_zero,sub_zero]
      have h : Real.cos t₀*(r*Real.sin t₀) = Real.sin t₀*(r*Real.cos t₀) := by ring
      exact ⟨(mul_pos hr s).le,h.le,h⟩
  · refine ⟨0,by simp,arc_ray 1 1 one_ne_zero ?_⟩
    intro r hr
    simpa [onEdge] using (mul_pos s hr).le
  · exact ⟨swap 0,swap_maps (by simp),arc_circle⟩

#print axioms arc
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
