import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lifts of two disjoint strands in an annulus

Angles are measured in complete turns in a chart on the strip. The
origins at its two ends may differ. After choosing an initial ordering,
only the offsets of the endpoints within a turn enter the argument. -/
namespace Klein.StripOrder
open Set
set_option Elab.async false

variable {f g : ℝ → ℝ} {δ : ℝ} {m n : ℤ}

/-- The distance of the two lifts stays in the original unit interval. -/
theorem between (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (avoid : ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℤ, g s - f s ≠ k)
    (start : g 0 - f 0 ∈ Ioo (0:ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    g s - f s ∈ Ioo (0:ℝ) 1 := by
  have h := (hg.sub hf).mono (Icc_subset_Icc_right hs.2)
  constructor
  · by_contra! e
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hs.1 h
      (show (0:ℝ) ∈ Icc _ _ from ⟨e,start.1.le⟩)
    exact avoid t ⟨ht.1,ht.2.trans hs.2⟩ 0 (by simpa using eq)
  · by_contra! e
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hs.1 h
      (show (1:ℝ) ∈ Icc _ _ from ⟨start.2.le,e⟩)
    exact avoid t ⟨ht.1,ht.2.trans hs.2⟩ 1 (by simpa using eq)

/-- Decompose a terminal separation into the distance of the selected
endpoints within a turn and the difference of the winding numbers. -/
theorem equal_of_gap {d r : ℝ} (gap : d ∈ Ioo (0:ℝ) 1)
    (offset : r ∈ Ioo (0:ℝ) 1) (last : d = r + n - m) : m = n := by
  have a : (-1:ℝ) < ((n-m:ℤ):ℝ) ∧ ((n-m:ℤ):ℝ) < 1 := by
    rw [Int.cast_sub]
    constructor <;> linarith only [gap.1,gap.2,offset.1,offset.2,last]
  have b : -1 < n-m ∧ n-m < 1 := by exact_mod_cast a
  omega

/-- The two initial and final angular separations can be unequal. -/
theorem ordered {r : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (avoid : ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℤ, g s - f s ≠ k)
    (start : g 0 - f 0 ∈ Ioo (0:ℝ) 1) (offset : r ∈ Ioo (0:ℝ) 1)
    (f1 : f 1 = δ + m) (g1 : g 1 = δ + r + n) : m = n :=
  equal_of_gap (between hf hg avoid start 1 (by simp)) offset (by rw [f1,g1];ring)

/-- Half-turn separation at both ends, as for the two perpendicular feet. -/
theorem common (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (avoid : ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℤ, g s - f s ≠ k)
    (f0 : f 0 = 0) (g0 : g 0 = 1/2) (f1 : f 1 = δ + m) (g1 : g 1 = δ + 1/2 + n) :
    m = n :=
  ordered hf hg avoid (by norm_num [f0,g0]) (by norm_num) f1 g1

/-- The disjointness condition can be checked after projection to the annulus. -/
theorem projected (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (disjoint : ∀ s ∈ Icc (0:ℝ) 1, Int.fract (f s) ≠ Int.fract (g s))
    (f0 : f 0 = 0) (g0 : g 0 = 1/2) (f1 : f 1 = δ + m) (g1 : g 1 = δ + 1/2 + n) :
    m = n :=
  common hf hg (fun s hs k h => disjoint s hs (Int.fract_eq_fract.mpr ⟨k,h⟩).symm)
    f0 g0 f1 g1

#print axioms common
#print axioms projected
end Klein.StripOrder
