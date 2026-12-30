import NFiniteFrame

/-! # Finite energy of smooth functions on the central algebraic model

The normalized derivative on the two sheets agrees almost everywhere
with the raised scalar in a centered disk, divided by twice the phase.
The disk coefficient has continuous norm, hence is bounded by compactness.
-/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Metric Filter Topology
open Crossing.DiskOps
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 21000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X → ℂ → X} (c : Tube.Centered p)
    (j : X → Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

include c cov meas in
theorem derivative_finite {μ : Measure X} [IsFiniteMeasure μ]
    (mp : MeasurePreserving j μ (SheetArea.measure ρ)) (emb : MeasurableEmbedding j)
    (w : functions) : MemLp (derivative ρ w) 2 (SheetArea.measure ρ) := by
  let f := R c 0 (w ∘ j)
  let h (x : X) := f x / (2 * m.phase (j x) 0)
  have smooth : Reg c 0 1 f := Reg.up (k:=0) (m.scalar_reg c j cov w).c1
  obtain ⟨b,hb⟩ := (isCompact_range smooth.norm_cont).bddAbove
  have mh : Measurable h := (smooth.measurable meas).div
    ((m.phase_meas c j cov meas mp.measurable).const_mul 2)
  have mem : MemLp h 2 μ := by
    apply MemLp.of_bound mh.aestronglyMeasurable (b / 2)
    filter_upwards with x
    dsimp only [h]
    rw [norm_div,norm_mul,m.unit _ (mem_ball_self one_pos),mul_one]
    simpa using div_le_div_of_nonneg_right
      (show ‖f x‖ ≤ b from hb (Set.mem_range_self x)) (by norm_num : (0:ℝ) ≤ 2)
  rw [← mp.map_eq,emb.memLp_map_measure_iff]
  letI : NoAtoms (SheetArea.measure ρ) := SheetArea.nonatomic ρ
  apply mem.ae_eq
  filter_upwards [mp.quasiMeasurePreserving.ae (regular_full (SheetArea.measure ρ) (Equiv.refl Point))]
    with x hx
  have ne := norm_ne_zero_iff.mp ((m.unit (j x) (mem_ball_self one_pos)).trans_ne one_ne_zero)
  dsimp only [h,f]
  rw [m.scalar_raise c j cov w x hx,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero ne)]
  rfl

#print axioms derivative_finite
end
end Bolza.Geo.HyperbolicData
