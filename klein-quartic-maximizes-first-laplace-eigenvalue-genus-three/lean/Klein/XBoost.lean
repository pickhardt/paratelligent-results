import XDisk

/-! # Real translations in strip coordinates
The exponential changes a translation by L into dilation by exp L.
The Cayley transform then gives a disk motion. This identifies the
deck action on the entire strip, including both sides of the seam. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 37000

def cayley (z : ℂ) := (z-1)/(z+1)

def boost (L : ℝ) : Motion where
  origin := ((Real.exp L - 1) / (Real.exp L + 1) : ℝ)
  phase := 1
  inside := by
    have h := Real.exp_pos L
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < Real.exp L + 1),
      div_lt_one (by positivity),abs_lt]
    constructor <;> linarith
  unit := norm_one

private theorem boost_den (L : ℝ) (z : ℂ) (h : z+1 ≠ 0) :
    (boost L).den (cayley z) * ((Real.exp L : ℂ)+1) * (z+1) =
      2 * ((Real.exp L : ℂ)*z+1) := by
  have a : (Real.exp L : ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : Real.exp L + 1 ≠ 0)
  simp only [boost,Motion.den,cayley,Complex.conj_ofReal,one_mul]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]
  generalize (Real.exp L : ℂ) = E at a ⊢
  field_simp
  ring

theorem boost_apply (L : ℝ) (z : ℂ) (hz : ‖cayley z‖ < 1) (h : z+1 ≠ 0) :
    (boost L).atZ (cayley z) = cayley (Real.exp L * z) := by
  have a : (Real.exp L : ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : Real.exp L + 1 ≠ 0)
  have b : (Real.exp L : ℂ)*z+1 ≠ 0 := by
    intro e
    have t := boost_den L z h
    rw [e,mul_zero] at t
    exact mul_ne_zero (mul_ne_zero ((boost L).den_ne hz) a) h t
  change ((boost L).origin + 1*cayley z) / (boost L).den (cayley z) =
    ((Real.exp L : ℂ)*z-1) / ((Real.exp L : ℂ)*z+1)
  rw [div_eq_div_iff ((boost L).den_ne hz) b]
  simp only [boost,Motion.den,cayley,Complex.conj_ofReal,one_mul]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one]
  generalize (Real.exp L : ℂ) = E at a ⊢
  field_simp
  ring

private theorem exp_shift (s y L : ℝ) :
    Complex.exp ((↑(s+L):ℂ) + y * Complex.I) =
      Real.exp L * Complex.exp ((s:ℂ) + y * Complex.I) := by
  rw [Complex.ofReal_add,add_comm (s:ℂ),add_assoc,Complex.exp_add,Complex.ofReal_exp]

variable (W : StripPoint → ℂ) (k : ℝ → ℝ)
    (h : ∀ x, W x = cayley (Complex.exp ((x.1:ℂ) + (k x.2 : ℂ)*Complex.I)))
    (p : ∀ x, ‖W x‖ < 1)

include h p in
theorem exp_ne (x : StripPoint) :
    Complex.exp ((x.1:ℂ) + (k x.2 : ℂ)*Complex.I) + 1 ≠ 0 := by
  intro e
  have v := p (x.1 + Real.log 2,x.2)
  rw [h] at v
  simp only [exp_shift,Real.exp_log (by norm_num : (0:ℝ) < 2),
    eq_neg_of_add_eq_zero_left e,Complex.ofReal_ofNat,mul_neg,mul_one] at v
  have q : cayley (-2) = 3 := by unfold cayley; norm_num
  rw [q] at v
  norm_num at v

include h p in
theorem periodicity (d : Motion) (L : ℝ)
    (e : ∃ f ∈ gamma, d.comp (boost L) = f.comp d) (x : StripPoint) :
    Related gamma (d.atZ (W (x.1+L,x.2))) (d.atZ (W x)) := by
  obtain ⟨f,hf,t⟩ := e
  apply orbit_symm (d.maps (p x))
  refine ⟨f,hf,?_⟩
  rw [←f.comp_apply d (p x),←t,d.comp_apply _ (p x)]
  congr 1
  have a := p x
  rw [h] at a
  rw [h,boost_apply L _ a (exp_ne W k h p x),h]
  simp only [exp_shift]

#print axioms boost_apply
#print axioms periodicity
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
