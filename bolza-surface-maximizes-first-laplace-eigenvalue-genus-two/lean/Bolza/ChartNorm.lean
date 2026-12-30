import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The fifth bracket in a complex quintic chart (§§3.1–3.3)

The branch polynomial and accessory quadratic are complex. Taking norms
only after subtracting endpoint coefficients preserves the doubling of the
leading b term when d = −1. -/

namespace Bolza
noncomputable section

structure Quintic where
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  σ : ℂ
  τ : ℂ
  υ : ℂ

namespace Quintic

def eval (p : Quintic) (z : ℂ) : ℂ := z^5+p.b*z^3+p.c*z^2+p.d*z+p.e

def n4 (p : Quintic) : ℂ :=
  (39.6 : ℝ)*p.b + 42*p.τ + 2016*p.σ^2

def n3 (p : Quintic) : ℂ :=
  (79.2 : ℝ)*p.c - (50.4 : ℝ)*p.b*p.σ - 168*p.υ + 4032*p.σ*p.τ

def n1 (p : Quintic) : ℂ :=
  -396*p.e - (15.84 : ℝ)*p.b*p.c - (50.4 : ℝ)*p.b*p.υ +
    (67.2 : ℝ)*p.c*p.τ - 168*p.d*p.σ + 4032*p.τ*p.υ

def n0 (p : Quintic) : ℂ :=
  (39.6 : ℝ)*p.b*p.d - (15.84 : ℝ)*p.c^2 - (16.8 : ℝ)*p.c*p.υ -
    252*p.e*p.σ + 42*p.d*p.τ + 2016*p.υ^2

private theorem append {a : ℂ} {r : ℝ} (h : ‖a‖ ≤ r) (b : ℂ) :
    ‖a+b‖ ≤ r+‖b‖ := (norm_add_le _ _).trans (add_le_add h le_rfl)

theorem triangles (p : Quintic) :
    39.6*‖p.b‖ ≤ ‖p.n4‖+42*‖p.τ‖+2016*‖p.σ‖^2 ∧
    79.2*‖p.c‖ ≤ ‖p.n3‖+50.4*‖p.b‖*‖p.σ‖+168*‖p.υ‖+4032*‖p.σ‖*‖p.τ‖ ∧
    396*‖p.e‖ ≤ ‖p.n1‖+15.84*‖p.b‖*‖p.c‖+50.4*‖p.b‖*‖p.υ‖+
      67.2*‖p.c‖*‖p.τ‖+168*‖p.d‖*‖p.σ‖+4032*‖p.τ‖*‖p.υ‖ := by
  refine ⟨?_,?_,?_⟩
  · have eq : p.n4 + -(42*p.τ) + -(2016*p.σ^2) = (39.6 : ℝ)*p.b := by
      unfold n4
      ring
    have h := append (norm_add_le p.n4 (-(42*p.τ))) (-(2016*p.σ^2))
    rw [eq] at h
    simp only [Complex.norm_mul,norm_neg,Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at h
    norm_num [abs_div] at h ⊢
    exact h
  · have eq : p.n3 + (50.4 : ℝ)*p.b*p.σ + 168*p.υ + -(4032*p.σ*p.τ) = (79.2 : ℝ)*p.c := by
      unfold n3
      ring
    have h := append (append (norm_add_le p.n3 ((50.4 : ℝ)*p.b*p.σ)) (168*p.υ)) (-(4032*p.σ*p.τ))
    rw [eq] at h
    simp only [Complex.norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at h
    norm_num [abs_div] at h ⊢
    exact h
  · have eq : p.n1 + (15.84 : ℝ)*p.b*p.c + (50.4 : ℝ)*p.b*p.υ +
        -((67.2 : ℝ)*p.c*p.τ) + 168*p.d*p.σ + -(4032*p.τ*p.υ) = -396*p.e := by
      unfold n1
      ring
    have h := append (append (append (append (norm_add_le p.n1 ((15.84 : ℝ)*p.b*p.c))
      ((50.4 : ℝ)*p.b*p.υ)) (-((67.2 : ℝ)*p.c*p.τ))) (168*p.d*p.σ)) (-(4032*p.τ*p.υ))
    rw [eq] at h
    simp only [Complex.norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] at h
    norm_num [abs_div] at h ⊢
    exact h

/-- Keeping the endpoint difference intact allows a single Hilbert space
estimate of its norm. The τ terms reinforce each other after normalization. -/
theorem endpoints (p : Quintic) (hd : p.d = -1) :
    79.2*‖p.b‖ ≤ ‖p.n4-p.n0‖+84*‖p.τ‖+2016*‖p.σ‖^2+2016*‖p.υ‖^2+
      15.84*‖p.c‖^2+16.8*‖p.c‖*‖p.υ‖+252*‖p.e‖*‖p.σ‖ := by
  have eq : (p.n4-p.n0) + -(84*p.τ) + -(2016*p.σ^2) + 2016*p.υ^2 +
      -((15.84 : ℝ)*p.c^2) + -((16.8 : ℝ)*p.c*p.υ) + -(252*p.e*p.σ) =
      (79.2 : ℝ)*p.b := by
    unfold n4 n0
    rw [hd,show (79.2 : ℝ) = 39.6+39.6 by norm_num,Complex.ofReal_add]
    ring
  have h := append (append (append (append (append (norm_add_le (p.n4-p.n0) (-(84*p.τ)))
    (-(2016*p.σ^2))) (2016*p.υ^2)) (-((15.84 : ℝ)*p.c^2)))
    (-((16.8 : ℝ)*p.c*p.υ))) (-(252*p.e*p.σ))
  rw [eq] at h
  simp only [Complex.norm_mul,norm_neg,Complex.norm_pow,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_ofNat] at h
  norm_num [abs_div] at h ⊢
  exact h

end Quintic
end
end Bolza

#print axioms Bolza.Quintic.triangles
#print axioms Bolza.Quintic.endpoints
