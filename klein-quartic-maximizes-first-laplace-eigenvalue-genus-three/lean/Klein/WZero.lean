import WScalar
import WPole

/-! The zero-mode hypothesis follows from a single smooth section and
simplicity of the zero slot in the ordered scalar spectrum. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : Domain H μ ν} {g : ℝ}

namespace ScalarRead
variable (r : ScalarRead d)

theorem read_ext {x y : H} (h : ∀ᵐ p ∂ν, r.read x p = r.read y p) : x = y := by
  have v : ∀ᵐ p ∂ν, r.read (x-y) p ^ 2 = (0:ℝ) := by
    filter_upwards [h] with p hp
    simp [hp]
  have b := (r.edgeNorm (x-y)).2
  rw [integral_congr_ae v,integral_zero] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b.symm))

theorem one (h : r.ScalarSmooth) :
    ∃ z, d.calculus.global z ∧ d.lap z = 0 ∧ ∀ x, r.value z x = 1 := by
  obtain ⟨z,m⟩ := h (fun _ _ => 1) (fun _ => contDiff_const)
  refine ⟨z,⟨?_,?_⟩,?_,m.value⟩
  · change d.left z - d.right z = 0
    apply sub_eq_zero.mpr
    apply r.read_ext
    filter_upwards [m.left false,m.right false] with p hp hq
    exact hp.trans hq.symm
  · change d.nl z - d.nr z = 0
    apply sub_eq_zero.mpr
    apply r.read_ext
    filter_upwards [m.left true,m.right true] with p hp hq
    simp [rtraceAt,reverse] at hp hq
    exact hp.trans hq.symm
  · have v : ∀ᵐ x ∂μ, r.repr (d.lap z) x ^ 2 = 0 := by
      filter_upwards [m.second,r.laplace z] with x hx he
      rw [he,hx,hx]
      simp [rhessianAt,rpartialLine]
    have t := (r.isometry (d.lap z)).2
    rw [integral_congr_ae v,integral_zero] at t
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp t.symm)

theorem zero_mode [CompleteSpace H] (b : ScalarBasis d g) (h : r.ScalarSmooth) :
    ∃ c, ∀ x, r.value (b.mode 0) x = c := by
  obtain ⟨z,hz,e,l⟩ := r.one h
  obtain ⟨s,rfl⟩ := b.constant z hz e
  have p (x) : s * r.value (b.mode 0) x = 1 := by
    simpa only [map_smul,Pi.smul_apply,smul_eq_mul] using l x
  refine ⟨s⁻¹,fun x => ?_⟩
  have hn : s ≠ 0 := by intro hs; have := p x; simp [hs] at this
  rw [← one_div,eq_div_iff hn,mul_comm,p]

#print axioms zero_mode
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard
