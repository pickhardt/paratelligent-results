import SixteenAtlas

/-! # Radial coordinate formulas in the given chart

These statements refer directly to the function U and to integrals of
arbitrary continuous radial weights. The angular statement holds throughout
the universal disk. The integral identities on the surface use the smaller
disk where the gap guarantees injectivity. -/
namespace Bolza.Disk.Atlas
open MeasureTheory Real Set Metric Bolza.Crossing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {P : JetPair ν} {d : ℝ} (a : Atlas P d) (x : X)

def A (t : ℝ) := average (energy (a.frames.f x) (a.frames.g x)) t

omit [T2Space X] [BorelSpace X] in
theorem angular_mean (t : ℝ) (ht : 0 ≤ t) (hlt : t < 1) :
    average (P.U ∘ a.cover x) t = (1-t)^2 * a.A x t := by
  have h (θ : ℝ) :
      (P.U ∘ a.cover x) (circleMap 0 (√t) θ) =
        (1-t)^2 * energy (a.frames.f x) (a.frames.g x) (circleMap 0 (√t) θ) := by
    have hz : ‖circleMap 0 (√t) θ‖ = √t := by
      rw [norm_circleMap_zero, abs_of_nonneg (sqrt_nonneg t)]
    have hb : circleMap 0 (√t) θ ∈ ball (0:ℂ) 1 := by
      rw [mem_ball, dist_zero_right, hz]
      exact (sqrt_lt' zero_lt_one).mpr (by simpa using hlt)
    rw [Function.comp_apply, a.frames.hu x _ hb, hz, sq_sqrt ht]
  simp only [A, average, h, intervalIntegral.integral_const_mul, mul_div_assoc]

omit [T2Space X] [BorelSpace X] in
theorem expansion :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ c 0 = P.U x ∧
      first (a.frames.f x) (a.frames.g x) ≤ c 1 ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 → HasSum (fun n => c n * t^n) (a.A x t) := by
  obtain ⟨u,hu₀,hu₁,U⟩ := angular (a.frames.hf x)
  obtain ⟨v,hv₀,hv₁,V⟩ := angular (a.frames.hg x)
  have h := (a.frames.hc x).jet
  refine ⟨fun n => ‖u n‖^2 + ‖v n‖^2, fun n => add_nonneg (sq_nonneg _) (sq_nonneg _),
    ?_, ?_, ?_⟩
  · dsimp only
    rw [hu₀,hv₀]
    exact h.1
  · dsimp only
    rw [hu₁,hv₁]
    exact h.2.2
  · intro t ht hlt
    rw [A, average_energy (a.frames.hf x) (a.frames.hg x) ht hlt]
    simpa only [add_mul] using (U t ht hlt).add (V t ht hlt)

theorem integrals (high : 3.838878 ≤ d) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 0.3547)
    (w : ℝ → ℝ) (hw : Continuous w) :
    let W := extend (a.cover x) b (fun z => w (‖z‖^2))
    (∫ y, W y ∂ν) = (∫ t in (0:ℝ)..b, w t / (1-t)^2) ∧
    (∫ y, W y * P.U y ∂ν) = ∫ t in (0:ℝ)..b, w t * a.A x t := by
  have hi := (a.injective high x).mono (patch_mono hb.2)
  have hlt : b < 1 := lt_of_le_of_lt hb.2 (by norm_num)
  have c : ContinuousOn (energy (a.frames.f x) (a.frames.g x)) (ball 0 1) :=
    ((a.frames.hf x).continuousOn.norm.pow 2).add ((a.frames.hg x).continuousOn.norm.pow 2)
  exact ⟨((a.frames.chart x).radial hb.1 hlt hi w hw).2,
    ((a.frames.chart x).lifted hb.1 hlt hi w hw c (a.frames.hu x)).2⟩

#print axioms angular_mean
#print axioms expansion
#print axioms integrals
end
end Bolza.Disk.Atlas
