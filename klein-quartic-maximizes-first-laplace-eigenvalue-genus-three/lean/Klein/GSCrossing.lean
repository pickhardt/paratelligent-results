import GSRanges
import GSMaximum

/-! # An unsplit crossing input for the eight-mode cluster

The raw data at each positive eigenvalue consist of a scalar and a vector
of eight real coefficients. The hypotheses are the two averaged crossing
identities and the two odd identities in each diagonal basis. Neither
the maximizing direction nor an orthogonalizing basis, truncated trace,
tail bound or witness inequality is assumed. -/
namespace Klein
open Finset Moments
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 19000

structure CrossingData (lam : ℕ → ℝ) where
  q : ℕ → ℝ
  E : ℕ → V
  H : ℕ → ℝ
  moments : Channels lam (fun i => q i ^ 2) (traceMass E) H
  odd : ∀ v : V, ‖v‖ = 1 → Nonempty (Diagonal lam q (fun i => ⟪v,E i⟫_ℝ))

namespace CrossingData
variable {lam : ℕ → ℝ} (a : CrossingData lam)

def frame (ord : Monotone lam) (gap : G ≤ lam 0)
    (unbounded : ∀ r : ℝ, ∃ n, r ≤ lam n) : SpectralFrame lam := by
  have g (i : ℕ) : G ≤ lam i := gap.trans (ord (Nat.zero_le i))
  let cut := cutoff_exists ord (unbounded 2.698)
  let N := cut.choose
  have lo : ∀ i ∈ range N, lam i ≤ 2.698 := cut.choose_spec.1
  have hi : ∀ i, 2.698 ≤ lam (i+N) := cut.choose_spec.2
  let compress := orthogonal_rows a.E N g lo
  let b := compress.choose
  let rows : SpectralRows := ⟨N,compress.choose_spec.choose,compress.choose_spec.choose_spec.1⟩
  have squared : ∀ j ∈ range 8, ∀ i ∈ range N,
      (rows.u j i)^2 = Scalar.P (lam i) * power b a.E j i := compress.choose_spec.choose_spec.2
  let s (j : Fin 8) : Slice lam a.H (fun i => ⟪b j,a.E i⟫_ℝ) :=
    (a.odd _ (b.orthonormal.1 j)).some.slice a.moments g
  let top := best s
  let m := top.choose
  let v (j : Fin 8) : Direction (a.H 1) (a.H 3) m :=
    let r := s j
    ⟨r.x,r.y,r.z,r.trace,r.unit,r.first,r.third,r.first.energy r.x r.y r.z,
      r.third.form r.x r.y r.z,rfl,rfl,top.choose_spec.2 j,r.spectral⟩
  let c := charges b N a.moments g
  refine {
    h0 := a.H 0, h1 := a.H 1, h3 := a.H 3, b := charge lam (traceMass a.E) N, m := m
    scalar := a.moments.data N g hi (fun i => sq_nonneg _) (fun i => div_nonneg (sq_nonneg _) (by norm_num))
    maximizer := top.choose_spec.1.choose
    attained := top.choose_spec.1.choose_spec
    direction := fun j => v (idx j)
    rows := rows
    power := power b a.E
    nonneg := fun _ _ _ => sq_nonneg _
    cutLow := lo
    cutHigh := hi
    square := squared
    cubicTail := ?_
    charge := c.choose
    highTrace := c.choose_spec.1
    highSeries := c.choose_spec.2
    lowTrace := low_eq lam b a.E N
  }
  intro j hj
  have eq : rows.mass j = ∑ i ∈ range N, Scalar.P (lam i)*power b a.E j i :=
    sum_congr rfl (squared _ hj)
  rw [eq]
  exact (hasSum_nat_add_iff' N).mpr (s (idx j)).cubic

include a in
theorem cluster_bound (ord : Monotone lam) (gap : G ≤ lam 0)
    (unbounded : ∀ r : ℝ, ∃ n, r ≤ lam n) : excess lam < 0.0142 :=
  (a.frame ord gap unbounded).bound ord gap

#print axioms frame
#print axioms cluster_bound
end CrossingData
end
end Klein
