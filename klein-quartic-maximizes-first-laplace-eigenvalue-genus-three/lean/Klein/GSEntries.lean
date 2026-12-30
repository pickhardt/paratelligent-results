import GSCrossing
import GSExtraction

/-! # Recovering both averaged channels from the entrywise equations

The six joint moments of the three real diagonal densities include
the constant function, with coefficient one in each density. We write
the holomorphic coefficient norms as d, e, f on the diagonal and
a, b, c off the diagonal. Their squares give the right hand sides.
The other three equations come from transposing the paired indices
and therefore carry a parity sign. Adding the resulting nine equations
yields the full contraction, whose spectral coefficient is the squared
Frobenius norm of the Hermitian coefficient matrix. -/
namespace Klein
open Moments
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

namespace Moments

def Pair (lam α β : ℕ → ℝ) (i : ℕ) (r : ℝ) : Prop :=
  HasSum (fun n => extraction i (lam n) * α n * β n)
    (r^2 - extraction i 0)

structure Pairing (lam α β γ : ℕ → ℝ) (i : ℕ) where
  d : ℝ
  e : ℝ
  f : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  alternating : i % 2 = 1 → d = 0 ∧ e = 0 ∧ f = 0
  aa : Pair lam α α i d
  bb : Pair lam β β i e
  cc : Pair lam γ γ i f
  ab : Pair lam α β i a
  ac : Pair lam α γ i b
  bc : Pair lam β γ i c

namespace Pairing
variable {lam α β γ : ℕ → ℝ} {i : ℕ} (s : Pairing lam α β γ i)

def total := s.d^2 + s.e^2 + s.f^2 + 2*(s.a^2 + s.b^2 + s.c^2)

def form (u v w : ℝ) :=
  s.d^2*u^2 + s.e^2*v^2 + s.f^2*w^2 +
    2*(s.a^2*u*v + s.b^2*u*w + s.c^2*v*w)

theorem joint (hi : i < 20) (u v w : ℝ) :
    HasSum (fun n => F i (lam n)*(u*α n+v*β n+w*γ n)^2)
      (s.form u v w - F i 0*(u+v+w)^2) := by
  have h := (((s.aa.mul_left (u^2)).add (s.bb.mul_left (v^2))).add
    (s.cc.mul_left (w^2))).add (((s.ab.mul_left (2*u*v)).add
      (s.ac.mul_left (2*u*w))).add (s.bc.mul_left (2*v*w)))
  simp only [Basis.extraction_eq hi] at h
  convert h using 1
  · funext n
    ring
  · unfold form
    ring
end Pairing

structure Densities (lam q p : ℕ → ℝ) (E : ℕ → V) where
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
  pair : ∀ i : ℕ, i < 20 → Pairing lam α β γ i
  /-- The moduli of the three off-diagonal spectral coefficients. -/
  r : ℕ → ℝ
  s : ℕ → ℝ
  t : ℕ → ℝ
  frobenius : ∀ n, ‖E n‖^2 + 3*(q n)^2 =
    α n^2 + β n^2 + γ n^2 + 2 * (r n^2+s n^2+t n^2)
  off : ∀ i : ℕ, ∀ hi : i < 20,
    HasSum (fun n => extraction i (lam n) * r n^2) ((-1:ℝ)^i*(pair i hi).a^2) ∧
    HasSum (fun n => extraction i (lam n) * s n^2) ((-1:ℝ)^i*(pair i hi).b^2) ∧
    HasSum (fun n => extraction i (lam n) * t n^2) ((-1:ℝ)^i*(pair i hi).c^2)

namespace Densities
variable {lam q p : ℕ → ℝ} {E : ℕ → V} (d : Densities lam q p E)

theorem full (i : ℕ) (hi : i < 20) :
    HasSum (fun n => extraction i (lam n) * (‖E n‖^2 + 3*(q n)^2))
      ((-1:ℝ)^i * (d.pair i hi).total - 3*extraction i 0) := by
  let u := d.pair i hi
  obtain ⟨r,s,t⟩ := d.off i hi
  have h := ((u.aa.add u.bb).add u.cc).add (((r.add s).add t).mul_left 2)
  convert h using 1
  · funext n
    rw [d.frobenius]
    ring
  · change (-1:ℝ)^i * u.total - 3*extraction i 0 = _
    unfold Pairing.total
    by_cases even : Even i
    · rw [even.neg_one_pow]
      ring
    · obtain ⟨A,B,C⟩ := u.alternating (by rw [Nat.even_iff] at even; omega)
      rw [A,B,C]
      dsimp [u]
      ring

def diagonal : Diagonal lam q p := by
  refine ⟨d.x,d.y,d.z,d.trace,d.unit,d.α,d.β,d.γ,d.scalar,d.project,?_⟩
  intro i hi
  have bound : i < 20 := by omega
  let t := d.pair i bound
  obtain ⟨a,b,c⟩ := t.alternating (by omega)
  refine ⟨t.a^2,t.b^2,t.c^2,sq_nonneg _,sq_nonneg _,sq_nonneg _,?_⟩
  intro u v w
  simpa only [Pairing.form,a,b,c,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
    using t.joint bound u v w

def H (i : ℕ) : ℝ :=
  if hi : i < 20 then (d.pair i hi).total / (9 + 3 * (-1:ℝ)^i) else 0

theorem nonneg (i : ℕ) : 0 ≤ d.H i := by
  unfold H
  split
  · apply div_nonneg
    · unfold Pairing.total
      positivity
    · rcases neg_one_pow_eq_or ℝ i with h|h <;> rw [h] <;> norm_num
  · exact le_rfl

theorem sum_scalar (i : ℕ) (hi : i < 20) :
    HasSum (fun n => F i (lam n) * q n^2) ((d.pair i hi).total/9 - F i 0) := by
  let t := d.pair i hi
  have h := (t.joint hi 1 1 1).div_const 9
  simp only [one_mul,d.scalar] at h
  convert h using 1
  · funext n
    ring
  · unfold Pairing.total Pairing.form
    dsimp [t]
    ring

theorem channels : Channels lam (fun n => q n ^ 2) (traceMass E) d.H := by
  refine ⟨?_,?_,d.nonneg⟩
  · intro i hi
    rw [scalarValue,H,dif_pos hi]
    convert d.sum_scalar i hi using 1
    rcases neg_one_pow_eq_or ℝ i with h|h <;> rw [h] <;> ring
  · intro i hi
    have t := d.full i hi
    simp only [Basis.extraction_eq hi] at t
    have e := (t.sub ((d.sum_scalar i hi).mul_left 3)).div_const 8
    rw [traceValue,H,dif_pos hi]
    convert e using 1
    · funext n
      unfold traceMass
      ring
    · rcases neg_one_pow_eq_or ℝ i with h|h <;> rw [h] <;> ring
end Densities
end Moments

structure EntryCrossing (lam : ℕ → ℝ) where
  q : ℕ → ℝ
  E : ℕ → V
  data : ∀ v : V, ‖v‖ = 1 → Densities lam q (fun n => ⟪v,E n⟫_ℝ) E

def EntryCrossing.crossing {lam : ℕ → ℝ} (a : EntryCrossing lam) : CrossingData lam := by
  let d := a.data (EuclideanSpace.single (0 : Fin 8) 1) (by simp)
  exact ⟨a.q,a.E,d.H,d.channels,fun v hv => ⟨(a.data v hv).diagonal⟩⟩

#print axioms EntryCrossing.crossing
end
end Klein
