import HDHolonomy
import GDTrial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A developed core and its translation length

In upper half-plane coordinates put the deck axis on the imaginary
axis. Translating through a period multiplies the height by exp d.
The integral of the vertical component alone detects this translation.
No geodesic representative of the deformed path is required. -/
namespace Klein.Core
open Box Box.Tetra Pants Real MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

structure Period (L : ℝ) (X Y u : ℝ → ℝ) (x : Box.Point) where
  height : ℝ → ℝ
  vert : ℝ → ℝ
  hor : ℝ → ℝ
  d : ℝ
  positive : 0 ≤ d
  start : 0 < height 0
  endpt : height L = exp d * height 0
  coframe : ∀ s ∈ Icc 0 L, HasDerivAt height (height s * vert s) s ∧ 0 < height s
  cont : ContinuousOn vert (Icc 0 L)
  metric : ∀ s ∈ Icc 0 L, hor s^2 + vert s^2 = exp (u s)^2 * ((1+X s)^2 + Y s^2)
  axis : (∃ k : Fin 12, k.val < 6 ∧ 2*x k = d) ∨
    (∃ i : Fin 15, 1/2 * Spin.trace (product x i.val (code i.val)) = cosh (d/2))

namespace Period
variable {L : ℝ} {X Y u : ℝ → ℝ} {x : Box.Point} (p : Period L X Y u x)

theorem vertical (h : 0 ≤ L) : (∫ s, p.vert s ∂arc L) = p.d := by
  have e : ∀ s ∈ uIcc (0:ℝ) L, HasDerivAt (fun r => log (p.height r)) (p.vert s) s := by
    rw [uIcc_of_le h]
    intro s hs
    obtain ⟨v,z⟩ := p.coframe s hs
    convert v.log z.ne' using 1
    field_simp
  have v : ContinuousOn p.vert (uIcc 0 L) := by rw [uIcc_of_le h]; exact p.cont
  rw [arc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt e v.intervalIntegrable,
    p.endpt,log_mul (exp_pos _).ne' p.start.ne',log_exp,add_sub_cancel_right]

include p in
theorem marked (h : 0 ≤ L) (a : ContinuousOn X (Icc 0 L)) (b : ContinuousOn Y (Icc 0 L))
    (c : ContinuousOn u (Icc 0 L)) : Dominates x (length L X Y u) := by
  have q : ContinuousOn (fun s => speed (X s) (Y s) (u s)) (Icc 0 L) :=
    (continuous_exp.comp_continuousOn c).mul
      (continuous_sqrt.comp_continuousOn (((continuousOn_const.add a).pow 2).add (b.pow 2)))
  have w : p.d ≤ length L X Y u := by
    rw [← p.vertical h]
    refine integral_mono_ae (p.cont.integrableOn_compact isCompact_Icc)
      (q.integrableOn_compact isCompact_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    unfold speed
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),← p.metric s hs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨p.positive.trans w,?_⟩
  rcases p.axis with ⟨k,hk,z⟩|⟨i,z⟩
  · exact Or.inl ⟨k,hk,by linarith⟩
  · rw [read_product,standard] at z
    refine Or.inr ⟨i,?_⟩
    rw [z]
    apply cosh_le_cosh.mpr
    rw [abs_of_nonneg (by linarith only [p.positive] : 0 ≤ p.d/2),
      abs_of_nonneg (by linarith only [w,p.positive] : 0 ≤ length L X Y u/2)]
    linarith only [w]

#print axioms marked
end Period
end
end Klein.Core
