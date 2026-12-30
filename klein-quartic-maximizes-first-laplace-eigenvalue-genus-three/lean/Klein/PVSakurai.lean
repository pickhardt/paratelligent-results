import FBoundary

/-! Componentwise relative volume comparison after cutting a surface
along a closed geodesic. In dimension two with curvature at least −1
and totally geodesic boundary, Sakurai's comparison factor is sinh.
Taking the limit at the boundary gives the absolute area estimate.
The two copies of the cut contribute total boundary length 2ℓ. -/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

structure Sakurai (X : Type) [MetricSpace X] (ℓ : ℝ) where
  S : Set X
  c : ℝ
  pos : 0 < c
  total : letI := borel X
          letI : BorelSpace X := ⟨rfl⟩
          (μH[2] : Measure X).real univ = c * (8*π)
  N : ℕ
  V : Fin N → ℝ → ℝ
  L : Fin N → ℝ
  perimeter : ∑ i, L i = 2*ℓ
  split : letI := borel X
          letI : BorelSpace X := ⟨rfl⟩
          ∀ t : ℝ, 0 ≤ t → area (μH[2] : Measure X) (fun x => infDist x S) t =
            c * ∑ i, V i t
  zero : ∀ i, V i 0 = 0
  collar : ∀ i, Tendsto (fun s => V i s / sinh s) (𝓝[>] 0) (𝓝 (L i))
  relative : ∀ i, ∀ s t : ℝ, 0 < s → s ≤ t → V i t * sinh s ≤ V i s * sinh t

namespace Sakurai
variable {X : Type} [MetricSpace X] {ℓ : ℝ} (b : Sakurai X ℓ)

theorem component (i : Fin b.N) (t : ℝ) (ht : 0 ≤ t) :
    b.V i t ≤ b.L i * sinh t := by
  rcases ht.eq_or_lt with rfl|h
  · simp [b.zero]
  apply (div_le_iff₀ (sinh_pos_iff.mpr h)).mp
  apply ge_of_tendsto (b.collar i)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs st
  exact (div_le_div_iff₀ (sinh_pos_iff.mpr h) (sinh_pos_iff.mpr hs)).mpr
    (b.relative i s t hs (le_of_lt st))

theorem upper (t : ℝ) (ht : 0 ≤ t) : ∑ i, b.V i t ≤ 2*ℓ * sinh t := by
  rw [←b.perimeter,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => b.component i t ht)

theorem ratio (s t : ℝ) (hs : 0 < s) (st : s ≤ t) :
    (∑ i, b.V i t) * sinh s ≤ (∑ i, b.V i s) * sinh t := by
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => b.relative i s t hs st)

include b in
theorem bounds : BoundaryBounds X ℓ := by
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  refine ⟨?_,fun x => infDist x b.S,fun _ => infDist_nonneg,lipschitz_infDist_pt b.S,?_,?_⟩
  · rw [b.total]
    exact mul_pos b.pos (by positivity)
  · intro t ht
    rw [b.split t ht,b.total]
    calc
      _ ≤ b.c * (2*ℓ * sinh t) * (4*π) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (b.upper t ht) b.pos.le) (by positivity)
      _ = _ := by ring
  · intro s t hs st
    rw [b.split t (hs.le.trans st),b.split s hs.le,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b.ratio s t hs st) b.pos.le

#print axioms component
#print axioms bounds
end Sakurai
end
end Klein.Hexagonal.Tubes
