import GSScalar
import ClusterDirection
import ClusterPoly
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # The two odd moments in a diagonal coordinate system

The coefficients α, β, γ are the positive-spectrum coefficients of
the three diagonal densities after a unitary change of holomorphic basis.
The odd crossing equations are stated for the square of an arbitrary
linear combination. Its constant coefficient is u+v+w. -/
namespace Klein.Moments
open Scalar
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

structure Diagonal (lam q p : ℕ → ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  trace : x+y+z = 0
  unit : x^2+y^2+z^2 = 1
  α : ℕ → ℝ
  β : ℕ → ℝ
  γ : ℕ → ℝ
  scalar : ∀ n, α n + β n + γ n = 3 * q n
  project : ∀ n, x * α n + y * β n + z * γ n = p n
  odd : ∀ i : ℕ, i = 1 ∨ i = 3 →
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ ∀ u v w : ℝ,
      HasSum (fun n => F i (lam n)*(u*α n + v*β n + w*γ n)^2)
        (2*(a*u*v+b*u*w+c*v*w) - F i 0*(u+v+w)^2)

structure Slice (lam H p : ℕ → ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  trace : x+y+z = 0
  unit : x^2+y^2+z^2 = 1
  first : OddMoment (H 1)
  third : OddMoment (H 3)
  spectral : ∀ u v w, 0 ≤ first.energy u v w
  cubic : HasSum (fun n => P (lam n)*p n^2)
    (first.energy x y z + 3/4 * third.form x y z)

namespace Diagonal
variable {lam q p T H : ℕ → ℝ} (d : Diagonal lam q p)
    (ch : Channels lam (fun n => q n^2) T H)
include ch

theorem restriction (i : ℕ) (hi : i = 1 ∨ i = 3) :
    ∃ M : OddMoment (H i), ∀ u v w : ℝ,
      HasSum (fun n => F i (lam n) * (u*d.α n + v*d.β n + w*d.γ n)^2)
        (M.form u v w - F i 0 * (u+v+w)^2) := by
  obtain ⟨a,b,c,ha,hb,hc,k⟩ := d.odd i hi
  have t := (ch.q i (by omega)).mul_left (9:ℝ)
  have s := k 1 1 1
  simp only [one_mul,d.scalar] at s
  have eq := s.unique (t.congr_fun (g := fun n => F i (lam n)*(3*q n)^2) (fun n => by ring))
  have sign : (-1:ℝ)^i = -1 := by rcases hi with rfl | rfl <;> norm_num
  rw [scalarValue,sign] at eq
  exact ⟨⟨a,b,c,ha,hb,hc,by linarith only [eq]⟩,k⟩

def slice (g : ∀ n, G ≤ lam n) : Slice lam H p := by
  let A := d.restriction ch 1 (Or.inl rfl)
  let B := d.restriction ch 3 (Or.inr rfl)
  let M := A.choose
  let N := B.choose
  have a (u v w : ℝ) :
      HasSum (fun n => (lam n-1)*(u*d.α n + v*d.β n + w*d.γ n)^2)
        (M.energy u v w) := by
    have h := (A.choose_spec u v w).neg
    change HasSum _ (-(M.form u v w - F 1 0 * (u+v+w)^2)) at h
    simp only [F1,sub_zero,one_mul] at h
    rw [OddMoment.energy,← neg_sub]
    apply h.congr_fun; intro n; ring
  refine ⟨d.x,d.y,d.z,d.trace,d.unit,M,N,?_,?_⟩
  · intro u v w
    rw [← (a u v w).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg
      (sub_nonneg.mpr ((by norm_num [G] : 1 ≤ G).trans (g n))) (sq_nonneg _)
  · have h := (a d.x d.y d.z).add ((B.choose_spec d.x d.y d.z).mul_left (3/4))
    simp only [d.trace,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,d.project] at h
    exact h.congr_fun (fun n => by rw [P,F3]; unfold Scalar.F3;ring)

#print axioms slice
end Diagonal
end
end Klein.Moments
