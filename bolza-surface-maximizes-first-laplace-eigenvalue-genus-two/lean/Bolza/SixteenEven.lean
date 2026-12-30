import SixteenNeumann
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Even extension of the Neumann mode by zero

The two halves agree to first order at the center because the initial
flux vanishes. At the rim both the shifted value and the terminal flux
vanish, so the exterior zero function has the same first jet there.
-/
namespace Bolza.Tube.Eigenmode
open Set
noncomputable section
set_option maxHeartbeats 1800000

variable {ξ : ℝ} (e : Eigenmode ξ)

def profile (x : ℝ) := if |x| ≤ 1 then e.f |x| else 0

theorem profile_val (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    e.profile x = e.f x := by
  rw [profile, abs_of_nonneg hx.1, if_pos hx.2]

theorem profile_even (x : ℝ) : e.profile (-x) = e.profile x := by
  simp only [profile, abs_neg]

theorem profile_zero (x : ℝ) (hx : 1 ≤ |x|) : e.profile x = 0 := by
  rcases hx.eq_or_lt with h|h
  · rw [profile, ← h, if_pos le_rfl, e.f_right]
  · rw [profile, if_neg (not_le.mpr h)]

theorem profile_nonneg (x : ℝ) : 0 ≤ e.profile x := by
  unfold profile
  split
  · exact e.f_nonneg _ ⟨abs_nonneg _,by assumption⟩
  · exact le_rfl

private def slope (x : ℝ) :=
  if |x| ≤ 1 then
    if 0 ≤ x then e.q x / weight x else -(e.q (-x) / weight (-x))
  else 0

private theorem slope_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    e.slope x = e.q x / weight x := by
  rw [slope, abs_of_nonneg hx.1, if_pos hx.2, if_pos hx.1]

private theorem slope_neg (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) :
    e.slope x = -(e.q (-x) / weight (-x)) := by
  rw [slope, abs_of_nonpos hx.2, if_pos (neg_le.mp hx.1)]
  rcases hx.2.eq_or_lt with h|h
  · simp [h,e.left]
  · exact if_neg (not_le.mpr h)

private theorem slope_zero (x : ℝ) (hx : 1 ≤ |x|) : e.slope x = 0 := by
  rcases hx.eq_or_lt with h|h
  · rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p] at h
      rw [← h,e.slope_pos 1 ⟨zero_le_one,le_rfl⟩,e.right,zero_div]
    · rw [abs_of_nonpos p] at h
      have eq : x = -1 := by rw [h, neg_neg]
      rw [eq,e.slope_neg (-1) ⟨le_rfl,by norm_num⟩,neg_neg,e.right,zero_div,neg_zero]
  · exact if_neg (not_le.mpr h)

private theorem closed_piece {s : Set ℝ} (cs : IsClosed s)
    {f d g v : ℝ → ℝ} (hf : ∀ x ∈ s, f x = g x) (hd : ∀ x ∈ s, d x = v x)
    (dg : ∀ x ∈ s, HasDerivAt g (v x) x) (cv : ContinuousOn v s) (x : ℝ) :
    HasDerivWithinAt f (d x) s x ∧ ContinuousWithinAt d s x := by
  by_cases hx : x ∈ s
  · rw [hd x hx]
    exact ⟨(dg x hx).hasDerivWithinAt.congr hf (hf x hx),
      (cv.congr (fun y hy => hd y hy)) x hx⟩
  · have hm : x ∉ closure s := by rwa [cs.closure_eq]
    exact ⟨HasFDerivWithinAt.of_not_mem_closure hm,continuousWithinAt_of_not_mem_closure hm⟩

private theorem regular (x : ℝ) :
    HasDerivAt e.profile (e.slope x) x ∧ ContinuousAt e.slope x := by
  have cv : ContinuousOn (fun t => e.q t / weight t) (Icc 0 1) :=
    e.q_cont.div weight_cont.continuousOn fun t _ => (weight_pos t).ne'
  have a := closed_piece isClosed_Icc e.profile_val e.slope_pos e.df cv x
  have m : MapsTo (fun t : ℝ => -t) (Icc (-1:ℝ) 0) (Icc 0 1) :=
    fun _ ht => ⟨neg_nonneg.mpr ht.2,neg_le.mp ht.1⟩
  have hv (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) : e.profile t = e.f (-t) :=
    (e.profile_even t).symm.trans (e.profile_val (-t) (m ht))
  have dg (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) :
      HasDerivAt (fun u => e.f (-u)) (-(e.q (-t) / weight (-t))) t := by
    simpa only [Function.comp_def,mul_neg,mul_one] using
      (e.df (-t) (m ht)).comp t (hasDerivAt_id' t).neg
  have b := closed_piece isClosed_Icc hv e.slope_neg dg
    (cv.comp continuous_neg.continuousOn m).neg x
  have c := closed_piece (s := {t : ℝ | 1 ≤ |t|})
    (isClosed_le continuous_const continuous_abs)
    (f := e.profile) (d := e.slope) (g := fun _ => 0) (v := fun _ => 0)
    e.profile_zero e.slope_zero (fun t _ => hasDerivAt_const t _) continuousOn_const x
  have all : Icc (0:ℝ) 1 ∪ Icc (-1) 0 ∪ {t : ℝ | 1 ≤ |t|} = univ := by
    ext t
    simp only [mem_union,mem_Icc,mem_setOf_eq,mem_univ,iff_true]
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      exact (le_total t 1).imp_left fun ht => Or.inl ⟨h,ht⟩
    · rw [abs_of_nonpos h]
      rcases le_total (-1) t with ht|ht
      · exact Or.inl (Or.inr ⟨ht,h⟩)
      · exact Or.inr (le_neg.mp ht)
  have d := (a.1.union b.1).union c.1
  have k := (a.2.union b.2).union c.2
  rw [all,hasDerivWithinAt_univ] at d
  rw [all,continuousWithinAt_univ] at k
  exact ⟨d,k⟩

theorem profile_C1 : ContDiff ℝ 1 e.profile := by
  have h : deriv e.profile = e.slope := funext fun x => (e.regular x).1.deriv
  rw [contDiff_one_iff_deriv,h]
  exact ⟨fun x => (e.regular x).1.differentiableAt,
    continuous_iff_continuousAt.mpr fun x => (e.regular x).2⟩

theorem profile_deriv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    deriv e.profile x = e.q x / weight x :=
  (e.regular x).1.deriv.trans (e.slope_pos x hx)

#print axioms profile_C1
#print axioms profile_deriv
end
end Bolza.Tube.Eigenmode
