import HSTaylor
import HSDecompose

/-! # The coefficient form of the multiple-state crossing relation

Kravchuk, Mazáč and Pal, *Automorphic Spectra and the Conformal Bootstrap*,
Comm. Amer. Math. Soc. **4** (2024), DOI 10.1090/cams/26, §3.9.
`Equations.taylor` is (3.111) after taking the coefficient of z^(m+2)
on each side. `Packet.exchange` is the first equality of (3.112).
The external analytic step includes taking the spectral sum termwise.
Modes are enumerated with multiplicity beginning at the first positive
eigenvalue. No projected moment, positivity or odd vanishing is given.
-/
namespace Klein.KMP
open Moments Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

structure Packet (i : ℕ) where
  dim : ℕ
  f : Fin 3 → Fin 3 → Fin dim → ℂ
  exchange : ∀ j k a, f k j a = (-1:ℂ)^(i+2) * f j k a

namespace Packet
variable {i : ℕ} (p : Packet i)

def product (j k l m : Fin 3) : ℂ :=
  ∑ a, p.f j k a * conj (p.f m l a)

def size (j k : Fin 3) := Real.sqrt (∑ a, ‖p.f j k a‖^2)

theorem vanishes (h : i % 2 = 1) (j : Fin 3) : p.size j j = 0 := by
  have e : Odd (i+2) := ⟨i/2+1, by omega⟩
  have z (a : Fin p.dim) : p.f j j a = 0 := by
    have u := p.exchange j j a
    rw [e.neg_one_pow,neg_one_mul] at u
    have z : (2:ℂ) * p.f j j a = 0 := by linear_combination u
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  simp [size,z]

theorem direct (j k : Fin 3) : p.product j k k j = ↑(p.size j k ^ 2) := by
  unfold product size
  rw [Real.sq_sqrt (by positivity)]
  simp only [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem reverse (j k : Fin 3) :
    p.product j k j k = (↑((-1:ℝ)^i * p.size j k ^ 2) : ℂ) := by
  rw [Complex.ofReal_mul, ← p.direct]
  unfold product
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [p.exchange j k a, map_mul, map_pow]
  push_cast
  simp only [map_neg,map_one,pow_add]
  ring
end Packet

structure Equations (lam : ℕ → ℝ) (d : Fields) (b : Basis3) where
  packet : ∀ i, Packet i
  taylor : ∀ m : ℕ, m < 20 → ∀ j k l r : Fin 3,
    HasSum (fun n => (crossed m (lam n) : ℂ) * (d.c b n j r * d.c b n k l))
      ((∑ i ∈ range (m+1), (discrete m i : ℂ) * (packet i).product j k l r) -
        (crossed m 0 : ℂ) * (d.c₀ b j r * d.c₀ b k l))

namespace Equations
variable {lam : ℕ → ℝ} {d : Fields} {b : Basis3} (a : Equations lam d b)

private theorem combine {m : ℕ} (hm : m < 20) (x : ℝ) (w : ℂ) :
    (crossed m x : ℂ) * w =
      ∑ i ∈ range (m+1), (discrete m i : ℂ) * (↑(extraction i x) * w) := by
  rw [Check.triangular hm, Complex.ofReal_sum,sum_mul]
  simp only [Complex.ofReal_mul,mul_assoc]

theorem project (j k l r : Fin 3) (i : ℕ) (hi : i < 20) :
    HasSum (fun n => (extraction i (lam n) : ℂ) * (d.c b n j r * d.c b n k l))
      ((a.packet i).product j k l r - (extraction i 0 : ℂ) * (d.c₀ b j r * d.c₀ b k l)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := a.taylor i hi j k l r
    have t := hasSum_sum (s := range i) (fun m hm =>
      (ih m (mem_range.mp hm) ((mem_range.mp hm).trans hi)).mul_left (discrete i m : ℂ))
    simp only [combine hi, sum_range_succ _ i,discrete_self,Complex.ofReal_one,one_mul] at h
    simp only [mul_sub,sum_sub_distrib] at t
    convert h.sub t using 1
    · funext n
      dsimp
      ring
    · ring

theorem joint (i : ℕ) (hi : i < 20) (j k : Fin 3) :
    Pair lam (system.density b d.q d.E j) (system.density b d.q d.E k) i
      ((a.packet i).size j k) := by
  have h := a.project j k k j i hi
  simp only [d.diag,d.mass,if_true,Packet.direct,one_mul,mul_one,
    ← Complex.ofReal_mul,← Complex.ofReal_sub] at h
  unfold Pair
  simpa only [Complex.ofReal_re, mul_assoc] using Complex.hasSum_re h

theorem off (i : ℕ) (hi : i < 20) (j k : Fin 3) (ne : j ≠ k) :
    HasSum (fun n => extraction i (lam n) * system.mag b (d.E n) j k^2)
      ((-1:ℝ)^i*((a.packet i).size j k)^2) := by
  have h := a.project j k j k i hi
  simp only [d.transposed b _ j k ne,d.mass,if_neg ne,if_neg ne.symm,
    Packet.reverse,zero_mul,mul_zero,sub_zero,← Complex.ofReal_mul] at h
  simpa only [Complex.ofReal_re] using Complex.hasSum_re h
end Equations
end
end Klein.KMP
