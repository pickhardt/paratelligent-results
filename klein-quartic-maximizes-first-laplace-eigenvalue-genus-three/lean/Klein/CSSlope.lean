import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The pointwise upper slope of a Lipschitz function

A nonnegative bound on the difference quotient may be imposed on any
sufficiently small ball. Taking the infimum of these bounds assigns slope zero
at isolated points. We verify the formula with shrinking suprema, transport by
isometries and Borel measurability.
-/
namespace Klein.Hexagonal
open MeasureTheory Set Metric
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {f : X → ℝ} {K : ℝ≥0}

def bounds (f : X → ℝ) (x : X) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ r > 0, ∀ y, dist x y < r → dist (f x) (f y) ≤ s * dist x y}

def slope (f : X → ℝ) (x : X) : ℝ := sInf (bounds f x)

theorem bound_lipschitz (h : LipschitzWith K f) (x : X) : (K : ℝ) ∈ bounds f x :=
  ⟨K.coe_nonneg, 1, one_pos, fun y _ => h.dist_le_mul x y⟩

theorem bounds_below (f : X → ℝ) (x : X) : BddBelow (bounds f x) :=
  ⟨0, fun _ h => h.1⟩

theorem slope_nonneg (f : X → ℝ) (x : X) : 0 ≤ slope f x :=
  Real.sInf_nonneg (fun _ h => h.1)

theorem slope_le (h : LipschitzWith K f) (x : X) : slope f x ≤ K :=
  csInf_le (bounds_below f x) (bound_lipschitz h x)

theorem slope_comp (e : X ≃ᵢ Y) (g : Y → ℝ) (x : X) :
    slope (g ∘ e) x = slope g (e x) := by
  suffices a : bounds (g ∘ e) x = bounds g (e x) by rw [slope, slope, a]
  ext s
  constructor
  · rintro ⟨p,r,a,h⟩
    refine ⟨p,r,a,fun z hz => ?_⟩
    obtain ⟨y,rfl⟩ := e.surjective z
    rw [e.dist_eq] at hz ⊢
    exact h y hz
  · rintro ⟨p,r,a,h⟩
    refine ⟨p,r,a,fun y hy => ?_⟩
    simpa only [e.dist_eq] using h (e y) (by rw [e.dist_eq]; exact hy)

/-- The zero quotient at the center keeps the set nonempty. -/
def quotients (f : X → ℝ) (x : X) (r : ℝ) :=
  (fun y => dist (f x) (f y) / dist x y) '' ball x r

theorem quotients_zero (f : X → ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    0 ∈ quotients f x r :=
  ⟨x, mem_ball_self hr, by simp⟩

theorem quotients_le {x : X} {r s : ℝ} (hs : 0 ≤ s)
    (h : ∀ y, dist x y < r → dist (f x) (f y) ≤ s * dist x y) :
    ∀ q ∈ quotients f x r, q ≤ s := by
  rintro q ⟨y,hy,rfl⟩
  rw [mem_ball, dist_comm] at hy
  by_cases d : x = y
  · subst y
    simpa only [dist_self, div_zero] using hs
  exact (div_le_iff₀ (dist_pos.mpr d)).mpr (h y hy)

theorem shrinking (h : LipschitzWith K f) (x : X) :
    slope f x = sInf ((fun r => sSup (quotients f x r)) '' Ioi 0) := by
  have a (r : ℝ) (p : 0 < r) : sSup (quotients f x r) ∈ bounds f x := by
    have b : BddAbove (quotients f x r) :=
      ⟨K, fun _ hq => quotients_le K.coe_nonneg (fun y _ => h.dist_le_mul x y) _ hq⟩
    refine ⟨le_csSup b (quotients_zero f x p), r,p,fun y hy => ?_⟩
    by_cases d : x = y
    · subst y; simp
    apply (div_le_iff₀ (dist_pos.mpr d)).mp
    exact le_csSup b ⟨y, by rw [mem_ball, dist_comm]; exact hy, rfl⟩
  have sub : (fun r => sSup (quotients f x r)) '' Ioi 0 ⊆ bounds f x := by
    rintro _ ⟨r,p,rfl⟩
    exact a r p
  apply le_antisymm
  · exact le_csInf ⟨_,1,(show (0:ℝ) < 1 from one_pos),rfl⟩ (fun _ u => csInf_le (bounds_below f x) (sub u))
  · refine le_csInf ⟨_,bound_lipschitz h x⟩ ?_
    rintro s ⟨h0,r,p,v⟩
    refine (csInf_le ((bounds_below f x).mono sub) ⟨r,p,rfl⟩).trans ?_
    exact csSup_le ⟨0,quotients_zero f x p⟩ (quotients_le h0 v)

/-- A fixed radius and rate give a closed condition on the center. -/
def controlled (f : X → ℝ) (r s : ℝ) :=
  {x | 0 ≤ s ∧ ∀ y, dist x y < r → dist (f x) (f y) ≤ s * dist x y}

theorem closed_controlled (h : Continuous f) (r s : ℝ) : IsClosed (controlled f r s) := by
  have t : controlled f r s = {x : X | 0 ≤ s} ∩
      ⋂ y : X, ({x | r ≤ dist x y} ∪ {x | dist (f x) (f y) ≤ s * dist x y}) := by
    ext x
    simp only [controlled, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_union,
      ← not_lt, ← imp_iff_not_or]
  rw [t]
  apply IsClosed.inter (isClosed_le continuous_const continuous_const)
  apply isClosed_iInter
  intro y
  have d := continuous_id.dist (continuous_const (y:=y))
  exact (isClosed_le continuous_const d).union
    (isClosed_le (h.dist continuous_const) (continuous_const.mul d))

theorem slope_measurable [MeasurableSpace X] [BorelSpace X] (h : LipschitzWith K f) :
    Measurable (slope f) := by
  apply measurable_of_Iio
  intro t
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have p (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have e : slope f ⁻¹' Iio t = ⋃ n, controlled f (δ n) (t - δ n) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨s,⟨u,r,v,w⟩,lt⟩ :=
        exists_lt_of_csInf_lt ⟨_,bound_lipschitz h x⟩ (show slope f x < t from hx)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min v (sub_pos.mpr lt))
      have l : s ≤ t - δ n := le_sub_comm.mp (lt_min_iff.mp hn).2.le
      refine ⟨n,u.trans l,fun y hy => ?_⟩
      exact (w y (hy.trans (lt_min_iff.mp hn).1)).trans
        (mul_le_mul_of_nonneg_right l dist_nonneg)
    · rintro ⟨n,u,v⟩
      exact lt_of_le_of_lt
        (csInf_le (bounds_below f x) (show t - δ n ∈ bounds f x from ⟨u,_,p n,v⟩))
        (sub_lt_self t (p n))
  rw [e]
  exact MeasurableSet.iUnion fun _ => (closed_controlled h.continuous _ _).measurableSet

end
end Klein.Hexagonal
