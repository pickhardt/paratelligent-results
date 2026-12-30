import HSNeumann

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-! Picone's identity with a removable singularity at a simple zero. -/
def boundary (P f Y : ℝ → ℝ) (x : ℝ) := P x * f x * (f x / Y x)

theorem removable {P f Y : ℝ → ℝ} {z u v : ℝ}
    (c : Continuous P) (d : HasDerivAt f u z) (h : HasDerivAt Y v z)
    (e : f z = 0) (b : Y z = 0) (nv : v ≠ 0) :
    ContinuousAt (boundary P f Y) z := by
  have l := (hasDerivAt_iff_tendsto_slope.mp d).div (hasDerivAt_iff_tendsto_slope.mp h) nv
  have m : Tendsto (fun t => f t / Y t) (𝓝[≠] z) (𝓝 (u/v)) := by
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nt : t - z ≠ 0 := sub_ne_zero.mpr ht
    change slope f z t / slope Y z t = f t / Y t
    simp only [slope_def_field,e,b,sub_zero,div_div_div_cancel_right₀ nt]
  suffices r : Tendsto (boundary P f Y) (𝓝[≠] z) (𝓝 (boundary P f Y z)) by
    unfold ContinuousAt
    conv_lhs => rw [← nhdsNE_sup_pure z]
    exact tendsto_sup.mpr ⟨r,tendsto_pure_nhds _ _⟩
  have q := ((c.continuousAt.mul d.continuousAt).continuousWithinAt
    (s:={z}ᶜ)).tendsto.mul m
  simpa only [boundary,e,mul_zero,zero_mul] using q

theorem square {P f Y : ℝ → ℝ} {t v w L : ℝ}
    (hw : 0 < w) (ne : Y t ≠ 0) (d : HasDerivAt f v t)
    (a : HasDerivAt Y (P t / w) t) (b : HasDerivAt P (-L * (Y t * w)) t) :
    HasDerivAt (boundary P f Y)
      ((v^2 - L * f t^2) * w - w * (v - P t * f t / (w*Y t))^2) t := by
  convert (b.mul d).mul (d.div a ne) using 1
  field_simp
  ring

#print axioms square

end
end Klein.Sys.Shooting

