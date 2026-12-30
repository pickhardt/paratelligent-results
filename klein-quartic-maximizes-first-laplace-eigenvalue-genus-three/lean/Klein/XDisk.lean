import XJoin
import XWidth
import XTransfer
import XMeasured
/-! The collar lift uses the disk coordinate of the scalar eigenbasis.
All geometric identifications are independent of that basis. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

def rect := Set.Icc 0 (mark 18) ×ˢ Set.Icc 0 width

structure Tube where
  F : StripPoint → ℂ
  inside : ∀ x, ‖F x‖ < 1
  smooth : ContDiff ℝ 2 F
  cr : ∀ x ∈ rect, ∀ᶠ t in 𝓝 x, fderiv ℝ F t sy = Complex.I * fderiv ℝ F t sx
  metric : ∀ x ∈ rect, ‖fderiv ℝ F x sx‖ =
    (Real.cos x.2)⁻¹ * factor (F x)
  wrap : ∀ r ∈ Set.Icc 0 width, ∀ᶠ t in 𝓝 ((0,r) : StripPoint),
    Related gamma (F (t.1+mark 18,t.2)) (F t)
  axis : ∀ n < 18, ∃ d ∈ gamma, ∀ y ∈ Atlas.interval,
    d.atZ (F (station n y,0)) = pathLift n y

theorem start_inside (s : Wall) : pt s (-1) ∈ sector := by
  change pt s (endY false) ∈ _
  rw [wall_endpoint]
  have z : (0:ℂ) ∈ sector := by simp [sector,Real.sqrt_nonneg]
  have p : (Column.edgeP : ℂ) ∈ sector := by
    have a := edge_range
    have b : 0 < Real.sin Column.t₀ :=
      Real.sin_pos_of_pos_of_lt_pi (by unfold Column.t₀; positivity)
        (by unfold Column.t₀; linarith only [Real.pi_pos])
    simpa [sector,Complex.norm_real,abs_of_pos a.1,a.2,edge_identity]
      using (mul_pos b a.1).le
  fin_cases s
  · exact z
  · exact z
  · exact p

open Symmetry.Projective ComplexColumn
theorem item_pos (n : ℕ) (h : n < 18) : (item (pathFace n)).sign = true := by
  rw [enumeration,pathFace,faceOf_rep]
  exact (Gallery.data _ (path_lt n h)).1.mp (path_bright n h)

theorem path_in_rect (n : ℕ) (h : n < 18) (y : ℝ) (hy : y ∈ Atlas.interval) :
    (station n y,0) ∈ rect := by
  let b := path n
  have lo := marks.monotone (Nat.zero_le n)
  rw [mark_zero] at lo
  have hi := marks.monotone (show n+1 ≤ 18 from h)
  rw [next_mark] at hi
  have hf : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1:ℝ) 1)] Glass.jac b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
      (jac_pos b t (Set.Ioc_subset_Icc_self ht)).le
  have r := intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 hf
    (Glass.jac_cont b).intervalIntegrable
  rw [jac_integral] at r
  have l : 0 ≤ ∫ t in (-1:ℝ)..y, Glass.jac b t :=
    intervalIntegral.integral_nonneg hy.1 fun t ht => (jac_pos b t ⟨ht.1,ht.2.trans hy.2⟩).le
  change mark n + Atlas.length (Glass.wallAt b) ≤ _ at hi
  refine ⟨?_,le_rfl,width_pos.le⟩
  change pos b (backwards n) (mark n) y ∈ Set.Icc (0:ℝ) (mark 18)
  cases backwards n <;> simp only [pos,Glass.turn,Bool.false_eq_true,↓reduceIte,
    Set.mem_Icc] <;> constructor <;> linarith

#print axioms path_in_rect
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
