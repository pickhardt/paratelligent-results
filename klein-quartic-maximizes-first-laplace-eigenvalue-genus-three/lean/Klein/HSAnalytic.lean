import HSKMP
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars

/-! # Coefficient comparison from the analytic KMP identity

We use equation (3.111) of Kravchuk, Mazáč and Pal as an equality
on a small closed disk about zero with normally convergent block
expansions. Divide by z² and use the removable value at zero.
`Relation` spells out the two hypergeometric series, using i = p−2
and m for the power of z. Its inputs are identities of functions,
without equations on individual Taylor coefficients.

The only infinite rearrangements below concern the normally summable
families on the disk. Uniqueness of the resulting complex power series
then implies the finite triangular system of HSKMP.
-/
namespace Klein.KMP
open Moments Finset FormalMultilinearSeries
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

/-- The two series after removing the common factor z². `S` denotes
the products of holomorphic coefficients, `c` the products of two real
spectrum couplings and `u` the constant-mode product. -/
def Relation (lam : ℕ → ℝ) (S c : ℕ → ℂ) (u : ℂ) : Prop :=
  ∃ r : ℝ≥0, 0 < r ∧ ∀ z : ℂ, ‖z‖ ≤ (r:ℝ) → ∃ L C : ℂ,
    HasSum (fun mi : (m : ℕ) × Fin (m+1) =>
       (discrete mi.1 mi.2 : ℂ) * S mi.2 * z^mi.1) L ∧
    HasSum (fun m : ℕ => (crossed m 0 : ℂ) * u * z^m) C ∧
    HasSum (fun mn : ℕ × ℕ =>
       (crossed mn.1 (lam mn.2) : ℂ) * c mn.2 * z^mn.1) (L-C)

private theorem unique {r : ℝ≥0} (hr : 0 < r) {w : ℕ → ℂ}
    (eq : ∀ z : ℂ, ‖z‖ ≤ (r:ℝ) → HasSum (fun m => w m * z^m) 0) (m : ℕ) : w m = 0 := by
  have atR : ‖((r:ℝ):ℂ)‖ = (r:ℝ) := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (r:ℝ) by positivity)]
  have cv := (eq _ atR.le).summable.norm
  have h : HasFPowerSeriesAt 0 (ofScalars ℂ w) (0:ℂ) := by
    refine ⟨(r:ℝ≥0∞),?_,ENNReal.coe_pos.mpr hr,?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable
      simpa only [norm_mul,norm_pow,atR,ofScalars_norm] using cv
    · intro z hz
      have hzp := EMetric.mem_ball.mp hz
      rw [edist_zero_right] at hzp
      have lt : ‖z‖₊ < r := ENNReal.coe_lt_coe.mp hzp
      simpa only [ofScalars_apply_eq,smul_eq_mul,Pi.zero_apply] using
        eq z (NNReal.coe_le_coe.mpr lt.le)
  simpa only [ofScalars_apply_eq,smul_eq_mul,one_pow,mul_one] using h.apply_eq_zero m 1

theorem Relation.coefficient {lam : ℕ → ℝ} {S c : ℕ → ℂ} {u : ℂ}
    (h : Relation lam S c u) (m : ℕ) :
    HasSum (fun n => (crossed m (lam n) : ℂ) * c n)
      ((∑ i ∈ range (m+1), (discrete m i : ℂ) * S i) - (crossed m 0 : ℂ)*u) := by
  obtain ⟨r,hr,eq⟩ := h
  let A (m : ℕ) := ∑ i ∈ range (m+1), (discrete m i : ℂ)*S i
  let B (m n : ℕ) := (crossed m (lam n) : ℂ)*c n
  let w (m : ℕ) := (A m - (crossed m 0 : ℂ)*u) - ∑' n, B m n
  have atR : ‖((r:ℝ):ℂ)‖ = (r:ℝ) := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (r:ℝ) by positivity)]
  obtain ⟨_,_,_,_,spec⟩ := eq _ atR.le
  have nz : ((r:ℝ):ℂ) ≠ 0 := by exact_mod_cast (NNReal.coe_pos.mpr hr).ne'
  have cv (i : ℕ) : Summable (B i) := by
    have t := (spec.summable.prod_factor i).mul_right ((((r:ℝ):ℂ)^i)⁻¹)
    simpa only [B,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nz),mul_one] using t
  have e : w m = 0 := by
    apply unique hr
    intro z hz
    obtain ⟨L,C,g,t,v⟩ := eq z hz
    have disc : HasSum (fun j => A j * z^j) L := by
      apply g.sigma
      intro j
      dsimp [A]
      rw [sum_mul,sum_range]
      exact hasSum_fintype _
    have cont : HasSum (fun j => (∑' n, B j n)*z^j) (L-C) :=
      v.prod_fiberwise fun j => (cv j).hasSum.mul_right (z^j)
    simpa only [w, sub_mul,sub_self] using ((disc.sub t).sub cont)
  have ee : A m - (crossed m 0 : ℂ)*u = ∑' n,B m n := sub_eq_zero.mp e
  change HasSum (B m) (A m - (crossed m 0 : ℂ)*u)
  rw [ee]
  exact (cv m).hasSum

structure MultipleStates (lam : ℕ → ℝ) (d : Fields) (b : Basis3) where
  packet : ∀ i, Packet i
  crossing : ∀ j k l r : Fin 3,
    Relation lam (fun i => (packet i).product j k l r)
      (fun n => d.c b n j r * d.c b n k l) (d.c₀ b j r * d.c₀ b k l)

def MultipleStates.equations {lam : ℕ → ℝ} {d : Fields} {b : Basis3}
    (a : MultipleStates lam d b) : Equations lam d b :=
  ⟨a.packet,fun m _ j k l r => (a.crossing j k l r).coefficient m⟩

#print axioms MultipleStates.equations
end
end Klein.KMP
