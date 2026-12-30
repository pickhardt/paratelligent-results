import HSGroups

/-! # From pointwise KMP to normal block convergence -/
namespace Klein.KMP
open Moments Normal Filter Finset
open scoped Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem direct_joint {S : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1/4) {L : ℂ}
    (pos : Summable (fun i => D i (1/4) * S i))
    (ordered : Series (fun i => D i z * S i) L) :
    HasSum (fun mi : (m : ℕ) × Fin (m+1) =>
       (discrete mi.1 mi.2 : ℂ) * S mi.2 * z^mi.1) L := by
  have sf := discrete_summable pos hz
  have e := sf.hasSum.prod_fiberwise (g := fun i => D i z * S i) (by
    intro i
    have t := (sf.prod_factor i).hasSum
    convert t using 1
    dsimp only [D]
    rw [← tsum_mul_right]
    apply tsum_congr
    intro j
    exact mul_right_comm _ _ _)
  have h := tendsto_nhds_unique ordered e.tendsto_sum_nat
  rw [h,← pack.hasSum_iff]
  exact sf.hasSum

theorem spectral_joint {lam : ℕ → ℝ} (p : ∀ n, 0 ≤ lam n) {c : ℕ → ℂ}
    {z : ℂ} (hz : ‖z‖ ≤ 1/4) {L : ℂ} {g : Groups}
    (neg : Summable (fun n => Normal.T (lam n) (-1/2) * c n))
    (ordered : Series (g.group (fun n => Normal.T (lam n) z * c n)) L) :
    HasSum (fun mn : ℕ × ℕ =>
       (crossed mn.1 (lam mn.2) : ℂ) * c mn.2 * z^mn.1) L := by
  have sf := spectral_summable p neg hz
  have e := sf.hasSum.prod_fiberwise (g := fun n => Normal.T (lam n) z * c n) (by
    intro n
    apply ((expandT (p n) (third (p n)) hz).mul_right (c n)).congr_fun
    intro m
    exact mul_right_comm _ _ _)
  have h := tendsto_nhds_unique ordered (g.regroup e)
  rw [h,← (Equiv.prodComm ℕ ℕ).hasSum_iff]
  exact sf.hasSum

def Published.normal {lam : ℕ → ℝ} {d : Fields} {b : Basis3} {g : Groups}
    (a : Published lam d b g) (p : ∀ n, 0 ≤ lam n) : MultipleStates lam d b := by
  refine ⟨a.packet,?_⟩
  intro j k l r
  refine ⟨⟨1/4,by norm_num⟩,NNReal.coe_pos.mp (show (0:ℝ) < 1/4 by norm_num),?_⟩
  intro z hz
  change ‖z‖ ≤ 1/4 at hz
  obtain ⟨L,u,v⟩ := a.identity z (Or.inl hz) j k l r
  refine ⟨L,1/(1-z)^2*(d.c₀ b j r * d.c₀ b k l),
    direct_joint (S := fun i => (a.packet i).product j k l r) hz (a.direct j k l r) u,?_,spectral_joint (g := g) (c := fun n => d.c b n j r * d.c b n k l) p hz (a.negative p j k l r) v⟩
  rw [← Tzero z]
  apply ((expandT (x := 0) le_rfl (third le_rfl) hz).mul_right (d.c₀ b j r * d.c₀ b k l)).congr_fun
  intro m
  exact mul_right_comm _ _ _

#print axioms Published.normal
end
end Klein.KMP
