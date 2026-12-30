import PVLiouville
/-! # Sampling the smooth flow and recovering the variational theorem -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {f u w : X → ℝ}

namespace Flow
def timeStep (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem positive (n : ℕ) : 0 < timeStep n := by unfold timeStep; positivity

theorem unit (n : ℕ) : timeStep n ∈ Icc (0:ℝ) 1 := by
  refine ⟨(positive n).le,div_le_self zero_le_one ?_⟩
  simp

theorem sample : Tendsto timeStep atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall positive⟩

theorem sample_deriv {p : ℝ → ℝ} {d : ℝ} (h : HasDerivAt p d 0) :
    Tendsto (fun n => (timeStep n)⁻¹ * (p (timeStep n) - p 0)) atTop (𝓝 d) := by
  have t := (hasDerivAt_iff_tendsto_slope.mp h).comp (sample.mono_right (nhdsGT_le_nhdsNE 0))
  simpa only [Function.comp_def,slope_def_field,sub_zero,div_eq_inv_mul] using t

variable (v : Flow μ f u w)

omit [BorelSpace X] in
theorem scaled {L : ℝ≥0} (b : ∀ x, LipschitzWith L (fun t => v.φ t x)) (n : ℕ) (x : X) :
    (timeStep n)⁻¹ * dist x (v.φ (timeStep n) x) ≤ L := by
  have e := (b x).dist_le_mul (timeStep n) 0
  rw [v.start,dist_comm _ x,Real.dist_eq,sub_zero,abs_of_pos (positive n)] at e
  rw [inv_mul_le_iff₀ (positive n),mul_comm]
  exact e

def motion [CompactSpace X] (hf : Continuous f) : Motion μ f u w :=
  let L := Classical.choose v.bounded
  let B := Classical.choose (v.uniform hf)
  { a := fun n => (timeStep n)⁻¹
    pos := fun n => (inv_pos.mpr (positive n)).le
    φ := fun n => v.φ (timeStep n)
    J := fun n => density v.φ f (timeStep n)
    cφ := fun _ => v.space _
    cJ := fun n => show Continuous ((Function.uncurry (density v.φ f)) ∘
      (fun x : X => (timeStep n,x))) from
        (v.density_cont hf).comp (continuous_const.prodMk continuous_id)
    change := fun _ => v.change hf _
    B := max (L:ℝ) B
    d_bound := fun n x => (v.scaled (Classical.choose_spec v.bounded) n x).trans (le_max_left _ _)
    j_bound := by
      intro n x
      apply le_trans _ (le_max_right _ _)
      rw [abs_mul, abs_of_pos (inv_pos.mpr (positive n)),inv_mul_le_iff₀ (positive n),mul_comm]
      exact Classical.choose_spec (v.uniform hf) _ (unit n) x
    small := fun x => by
      simpa only [Function.comp_def,v.start] using
        ((v.time x).tendsto 0).comp (sample.mono_right nhdsWithin_le_nhds)
    speed := fun x => by
      simpa only [Function.comp_def,div_eq_inv_mul] using (v.speed x).comp sample
    jac := fun x => by
      simpa only [neg_zero,v.start,v.one,one_mul] using sample_deriv (v.deriv hf x 0)
    along := fun x => by
      simpa only [v.start] using sample_deriv (v.chain x) }

#print axioms motion
end Flow
end
end Klein.Hexagonal.Poisson
