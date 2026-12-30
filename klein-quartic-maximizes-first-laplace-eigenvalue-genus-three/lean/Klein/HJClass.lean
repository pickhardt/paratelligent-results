import HJCovariant
/-! # Class sum on the two tangent representations

The only extra group facts are an identity index and the permutation
of the group by h ↦ g⁻¹h⁻¹g. This map preserves the selected order-eight
class. We evaluate its action by a second averaging, without assuming
centrality or scalar action. -/
namespace Klein.Stability.Symmetry
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

structure Conjugacy (T : Table) : Prop where
  unit : ∀ g, T.relative 0 g = g
  perm : ∀ g, Function.Bijective (fun h => T.relative g (T.relative h g))
  preserve : ∀ g h, T.cls (T.relative g (T.relative h g)) = 7 ↔ T.cls h = 7

def flag (T : Table) (g : G) : ℝ := if T.cls g = 7 then 1 else 0

def eigenvalue (s : Bool) : ℝ := if s then 7*√2 else -(7*√2)

namespace Six
variable {T : Table} {s : Bool} (a : Six T s) (c : Conjugacy T)

def central (i j : V) := ∑ h, flag T h * a.R h i j

include c in
theorem central_trace : (∑ i, a.central i i) = 6 * eigenvalue s := by
  unfold central
  rw [sum_comm]
  simp only [← mul_sum,a.character]
  have z := T.counts 0 (fun k => (if k=7 then 1 else 0) * weight s k)
  simp only [c.unit] at z
  unfold flag
  rw [z]
  cases s <;> simp +decide [weight,eigenvalue] <;> ring

theorem contract (g h : G) (i j : V) :
    (∑ k, ∑ l, a.R g i k*a.R g j l*a.R h k l) =
      a.R (T.relative g (T.relative h g)) j i := by
  rw [← a.orthogonal,dot]
  apply sum_congr rfl
  intro k _
  rw [← a.orthogonal h g k j,dot,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

include c in
theorem conjugate (g : G) (i j : V) :
    (∑ k, ∑ l, a.R g i k*a.R g j l*a.central k l) = a.central j i := by
  calc
    _ = ∑ h, flag T h * a.R (T.relative g (T.relative h g)) j i := by
      simp only [central,mul_sum,← a.contract g _ i j]
      rw [sum_comm (f:=fun h k => ∑ l, flag T h * (a.R g i k*a.R g j l*a.R h k l))]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      let e : Equiv.Perm G := Equiv.ofBijective _ (c.perm g)
      unfold central
      rw [← Equiv.sum_comp e (fun h => flag T h * a.R h j i)]
      apply sum_congr rfl
      intro h _
      change _ = flag T (T.relative g (T.relative h g)) * _
      simp only [flag,c.preserve]
      rfl

include c in
theorem central_scalar (i j : V) : a.central i j = delta i j * eigenvalue s := by
  have h : 336*a.central i j = ∑ g, ∑ k, ∑ l, a.R g j k*a.R g i l*a.central k l := by
    simp only [a.conjugate c,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have z : 336*a.central i j = 56*delta j i * ∑ k, a.central k k := by
    rw [h,sum_comm,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [← sum_mul,same]
    simp [delta]
  rw [a.central_trace c,show delta j i = delta i j by simp [delta,eq_comm]] at z
  linarith only [z]

#print axioms central_scalar
end Six
end
end Klein.Stability.Symmetry
