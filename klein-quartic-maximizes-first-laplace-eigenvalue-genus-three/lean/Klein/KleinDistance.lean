import XReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Distance between opposite points of the strip

At signed distance r from the core, the ratio of the imaginary part
of the exponential coordinate to its real part is sinh r. The Cayley
transform therefore gives a chord with normalized length |sinh r|.
The choice of the anchoring motion drops out of this ratio. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Real
open scoped ComplexConjugate

def pointR (s r : ℝ) := tube.F (s,arctan (sinh r))

theorem sinh_strip_bound {r : ℝ} (h : |r| ≤ 0.98) : |sinh r| ≤ 1.146 := by
  rw [abs_sinh]
  apply le_trans (sinh_strictMono.monotone h)
  have b : exp 0.98 ≤ 2.666 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have q := one_div_le_one_div_of_le (exp_pos _) b
  rw [sinh_eq,exp_neg,← one_div]
  linarith only [b,q]

theorem height_strip_bound {r : ℝ} (h : |r| ≤ 0.98) : |arctan (sinh r)| ≤ 1 := by
  have a : 0 ≤ arctan 0.1 := by
    rw [← arctan_zero]
    exact arctan_le_arctan (by norm_num)
  have b := le_tan a (arctan_lt_pi_div_two _)
  rw [tan_arctan] at b
  have e : arctan 1.146 ≤ arctan 1 + arctan 0.1 := by
    rw [arctan_add (by norm_num : (1:ℝ)*0.1 < 1)]
    exact arctan_le_arctan (by norm_num)
  rw [arctan_one] at e
  have m : arctan 1.146 ≤ 1 := by linarith only [e,b,pi_lt_d2]
  obtain ⟨l,u⟩ := abs_le.mp (sinh_strip_bound h)
  exact abs_le.mpr ⟨(neg_le_neg m).trans (by rw [← arctan_neg]; exact arctan_le_arctan l),
    (arctan_le_arctan u).trans m⟩

private theorem W_neg (s y : ℝ) : W (s,-y) = conj (W (s,y)) := by
  have a : Strip.height (-y) = -Strip.height y := by
    unfold Strip.height
    rw [mul_neg,←sub_eq_add_neg,sub_neg_eq_add]
    ring
  rw [W_cayley,W_cayley]
  simp only [a,cayley,map_div₀,map_sub,map_add,map_one,←Complex.exp_conj,
    Complex.ofReal_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

theorem pointR_neg (s r : ℝ) :
    pointR s (-r) = anchor.atZ (conj (W (s,arctan (sinh r)))) := by
  change anchor.atZ (W (s,arctan (sinh (-r)))) = _
  rw [sinh_neg,arctan_neg,W_neg]

private theorem cayley_im (z : ℂ) (h : z+1 ≠ 0) (t : ℝ) (e : z.im = t*z.re) :
    2*(cayley z).im = t*(1-‖cayley z‖^2) := by
  have nz : ‖z+1‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have a : 1 - ‖cayley z‖^2 = 4*z.re/‖z+1‖^2 := by
    rw [cayley,norm_div,div_pow,←Strip.gap,sub_div,div_self nz]
  rw [a,cayley,Complex.div_im,Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_im,Complex.one_im,Complex.add_re,Complex.one_re,Complex.sub_re,
    Complex.add_im,sub_zero,add_zero,e]
  ring

private theorem W_signed (s r : ℝ) (h : |r| ≤ 0.98) :
    2*(W (s,arctan (sinh r))).im = sinh r * (1-‖W (s,arctan (sinh r))‖^2) := by
  let x : StripPoint := (s,arctan (sinh r))
  apply cayley_im (Strip.E x) (Strip.E_ne x)
  have e : (Strip.argument (x.1,Strip.height x.2)).im = arctan (sinh r) := by
    simp [x,Strip.argument_apply,Strip.height_core (height_strip_bound h)]
  rw [Strip.E,Complex.exp_im,Complex.exp_re,e,sin_arctan,cos_arctan]
  ring

theorem pointR_exact (s r : ℝ) (h : |r| ≤ 0.98) :
    ‖pointR s (-r) - pointR s r‖^2 =
      sinh r ^ 2 * ((1-‖pointR s (-r)‖^2)*(1-‖pointR s r‖^2)) := by
  let z := W (s,arctan (sinh r))
  have hz : ‖z‖ < 1 := W_inside _
  have hq : ‖conj z‖ < 1 := by rw [Complex.norm_conj]; exact hz
  have a : ‖conj z - z‖^2 = (2*z.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.conj_re,Complex.sub_im,Complex.conj_im]
    ring
  have e : 2*z.im = sinh r * (1-‖z‖^2) := W_signed s r h
  rw [pointR_neg]
  change ‖anchor.atZ (conj z) - anchor.atZ z‖^2 =
    sinh r ^ 2 * ((1-‖anchor.atZ (conj z)‖^2)*(1-‖anchor.atZ z‖^2))
  rw [anchor.chordScale hq hz,anchor.boundaryScale hq,anchor.boundaryScale hz,
    Complex.norm_conj,a,e]
  ring

theorem pointR_dist (s r : ℝ) (h : |r| ≤ 0.98) :
    ‖pointR s (-r) - pointR s r‖^2 ≤
      (1.146:ℝ)^2 * ((1-‖pointR s (-r)‖^2)*(1-‖pointR s r‖^2)) := by
  have p (t : ℝ) : 0 ≤ 1-‖pointR s t‖^2 := by
    have k : ‖pointR s t‖ < 1 := tube.inside _
    nlinarith only [k,norm_nonneg (pointR s t)]
  rw [pointR_exact s r h]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (p _) (p _))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (sinh_strip_bound h) 2

#print axioms pointR_neg
#print axioms pointR_exact
#print axioms pointR_dist
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
