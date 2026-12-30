import HBSobolev
/-! # Orthogonal first projection and complementary resolvent

The projection and the resolvent act on arbitrary L² input. Their
images have matching traces. Only the two spectral windows and the
standard projection identities enter the argument.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Operators (c : Calculus H) (g : ℝ) where
  window : 2.575 < g ∧ g < 2.71
  constant : H →ₗ[ℝ] H
  P : H →ₗ[ℝ] H
  selfAdj : ∀ x y, ⟪c.u (P x),y⟫ = ⟪x,c.u (P y)⟫
  idem : ∀ x, P (c.u (P x)) = P x
  mean : ∀ x, constant (c.u (P x)) = 0
  first : ∀ x, c.global (P x) ∧ c.lap (P x) = g • c.u (P x)
  inverse : H →ₗ[ℝ] H
  solve : ∀ x, constant x = 0 → P x = 0 →
    c.global (inverse x) ∧ constant (c.u (inverse x)) = 0 ∧
    P (c.u (inverse x)) = 0 ∧ c.shifted (inverse x) = x
  next : ∀ w, c.global w → constant (c.u w) = 0 → P (c.u w) = 0 →
    5.5 * ‖c.u w‖^2 ≤ ⟪c.lap w,c.u w⟫

variable {g : ℝ} {c : Calculus H} (s : Operators c g) (f : H)
namespace Operators
def Y := s.P (c.u f)
def E := f - s.Y f
def W := s.inverse (c.u (s.E f))

theorem perp : ⟪c.u (s.Y f),c.u (s.E f)⟫ = 0 := by
  rw [E,Y,map_sub,s.selfAdj,map_sub,s.idem,sub_self,map_zero,inner_zero_right]

theorem pythagoras : ‖c.u f‖^2 = ‖c.u (s.Y f)‖^2 + ‖c.u (s.E f)‖^2 := by
  have e : c.u f = c.u (s.Y f) + c.u (s.E f) := by rw [E,map_sub,add_sub_cancel]
  conv_lhs => rw [e,norm_add_sq_real,s.perp f]
  ring

theorem firstEnergy : ‖c.d (s.Y f)‖^2 = g * ‖c.u (s.Y f)‖^2 := by
  obtain ⟨h,e⟩ := s.first (c.u f)
  rw [Y,c.energy h,e,real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem firstBochner : ‖c.dd (s.Y f)‖^2 =
    g^2 * ‖c.u (s.Y f)‖^2 + ‖c.d (s.Y f)‖^2 := by
  obtain ⟨h,e⟩ := s.first (c.u f)
  rw [Y,c.bochner _ h.1 h.2,e,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem firstGreen {j : ℝ} (a : ‖c.normal f‖ ≤ j) (b : ‖c.jump f‖ ≤ j) :
    |g-Column.ell| * ‖c.u (s.Y f)‖^2 ≤
    ‖c.shifted f‖ * ‖c.u (s.Y f)‖ + j * (‖c.p (s.Y f)‖ + ‖c.q (s.Y f)‖) := by
  have e : ⟪c.u f,c.u (s.Y f)⟫ = ‖c.u (s.Y f)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,Y,s.selfAdj,s.idem]
  have d : c.shifted (s.Y f) = (g-Column.ell) • c.u (s.Y f) := by
    rw [Calculus.shifted,Y,(s.first _).2,sub_smul]
  have h := c.residual f (s.Y f) a b (s.first _).1
  rwa [d,real_inner_smul_right,e,abs_mul,abs_of_nonneg (sq_nonneg ‖c.u (s.Y f)‖)] at h

theorem broken {j : ℝ} (a : ‖c.normal f‖ ≤ j) (b : ‖c.jump f‖ ≤ j) :
    ‖c.d (s.E f)‖^2 ≤ Column.ell * ‖c.u (s.E f)‖^2 + ‖c.shifted f‖ * ‖c.u (s.E f)‖ +
      j * (‖c.p (s.E f)‖ + ‖c.q (s.E f)‖) := by
  have h : c.global (s.Y f) := (s.first _).1
  apply c.brokenUpper
  · rwa [E,map_sub,h.2,sub_zero]
  · rwa [E,map_sub,h.1,sub_zero]
  · have eq : c.shifted (s.E f) = c.shifted f - (g-Column.ell) • c.u (s.Y f) := by
      rw [E,Y,Calculus.shifted,Calculus.shifted,map_sub,map_sub,(s.first _).2,sub_smul,smul_sub]
      abel
    rw [eq,inner_sub_left,real_inner_smul_left,s.perp,mul_zero,sub_zero]

variable (hf : s.constant (c.u f) = 0)
include hf

theorem complementary :
    c.global (s.W f) ∧ c.shifted (s.W f) = c.u (s.E f) ∧
    5.5 * ‖c.u (s.W f)‖^2 ≤ ‖c.d (s.W f)‖^2 := by
  obtain ⟨h,v,w,e⟩ := s.solve (c.u (s.E f))
    (by rw [E,Y,map_sub,map_sub,hf,s.mean,sub_self])
    (by rw [E,Y,map_sub,map_sub,s.idem,sub_self])
  exact ⟨h,e,(s.next _ h v w).trans_eq (c.energy h).symm⟩

theorem inverseEnergy : ‖c.d (s.W f)‖^2 ≤ Column.ell * ‖c.u (s.W f)‖^2 +
    ‖c.u (s.E f)‖ * ‖c.u (s.W f)‖ := by
  obtain ⟨h,e,_⟩ := s.complementary f hf
  have z := (le_abs_self _).trans (abs_real_inner_le_norm (c.u (s.E f)) (c.u (s.W f)))
  conv_lhs at z => rw [← e,Calculus.shifted,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [c.energy h]
  linarith only [z]

theorem inverseBochner : ‖c.dd (s.W f)‖^2 ≤
    (‖c.u (s.E f)‖ + Column.ell * ‖c.u (s.W f)‖)^2 + ‖c.d (s.W f)‖^2 := by
  obtain ⟨h,e,_⟩ := s.complementary f hf
  rw [Calculus.shifted,sub_eq_iff_eq_add] at e
  rw [c.bochner _ h.1 h.2,e]
  have t := norm_add_le (c.u (s.E f)) (Column.ell • c.u (s.W f))
  have nz : 0 ≤ Column.ell := by linarith only [Column.decimal.1]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nz] at t
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) t 2) _

theorem errorGreen {j : ℝ} (a : ‖c.normal f‖ ≤ j) (b : ‖c.jump f‖ ≤ j) :
    ‖c.u (s.E f)‖^2 ≤ ‖c.shifted f‖ * ‖c.u (s.W f)‖ +
    j * (‖c.p (s.W f)‖ + ‖c.q (s.W f)‖) := by
  obtain ⟨h,e,_⟩ := s.complementary f hf
  have t := c.residual f (s.W f) a b h
  have q : c.u f = c.u (s.Y f) + c.u (s.E f) := by rw [E,map_sub,add_sub_cancel]
  rw [e,q,inner_add_left,s.perp,zero_add,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)] at t
  exact t

#print axioms complementary
#print axioms errorGreen
end Operators
end
end Klein.Stability
