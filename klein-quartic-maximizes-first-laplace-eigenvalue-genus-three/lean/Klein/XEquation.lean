import XChain

/-! # The coordinate equation in terms of the real Hessian

The graph equation uses sixteen real coordinates. The corresponding
identity for each of the eight complex entries has the same factor,
since coordinate projection is real linear. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Atlas Broken

private theorem directional {f : ℂ → ℝ} {z : ℂ}
    (d : ContDiffAt ℝ 2 f z) (j : Bool) :
    rpartialLine j (rpartialLine j f) z =
      secondAt f z (Jet.direction j) (Jet.direction j) := by
  have p : HasDerivAt (Jet.along z j) (Jet.direction j) 0 := Jet.affine _ _
  have q : Jet.along z j 0 = z := by simp [Jet.along]
  have k := axis_derivative d (Jet.direction j) p q
  have eq : (fun s => rpartialLine j f (Jet.along z j s)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ f (Jet.along z j s) (Jet.direction j) := by
    have t : Filter.Tendsto (Jet.along z j) (𝓝 0) (𝓝 z) := by
      simpa only [q] using p.continuousAt.tendsto
    filter_upwards [t.eventually (d.eventually (by simp))] with s ds
    exact ((ds.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (Jet.affine _ (Jet.direction j)) (by simp)).deriv
  exact (k.congr_of_eventuallyEq eq).deriv

theorem ChartEquation.vector {P : Field} (e : ChartEquation g P) (t : ChartSmooth P)
    (i : Face) {z : ℂ} (hz : z ∈ Hurwitz.sector) :
    (-(factor z)^2) • (secondAt (P i) z 1 1 + secondAt (P i) z Complex.I Complex.I) =
      g • P i z := by
  have h := t.at_point i hz.1
  apply assemble_ext
  intro j
  have a := e j i z hz
  have d := (takeCoord j).contDiff.contDiffAt.comp z h
  rw [lapAt,directional d false,directional d true,second_component _ h,second_component _ h] at a
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul]
  exact a

theorem ChartEquation.entry {P : Field} (e : ChartEquation g P) (t : ChartSmooth P)
    (i : Face) (j : Fin 8) {z : ℂ} (hz : z ∈ Hurwitz.sector) :
    -(factor z : ℂ)^2 * (secondAt (fun w => P i w j) z 1 1 +
      secondAt (fun w => P i w j) z Complex.I Complex.I) = g * P i z j := by
  let p := PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) j
  have a := congrArg p (e.vector t i hz)
  have h := t.at_point i hz.1
  rw [map_smul,map_add,map_smul,Complex.real_smul,Complex.real_smul,Complex.ofReal_neg,
    Complex.ofReal_pow,← second_component p h,← second_component p h] at a
  exact a

#print axioms ChartEquation.entry
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
