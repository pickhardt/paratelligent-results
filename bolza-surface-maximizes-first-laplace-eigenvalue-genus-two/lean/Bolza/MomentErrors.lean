import MomentBare

/-! # Recovering bounded samples from an approximation in norm

The component errors are the only quantitative premises on corrected
fields. The slack in the raw estimates accommodates the correction. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
namespace Raw
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (r t : Raw μ)

structure Near : Prop where
  g : ∀ i, ‖t.g i - r.g i‖ ≤ allowance.f
  h : ∀ i, ‖t.h i - r.h i‖ ≤ allowance.e
  q : ∀ i, ‖t.q i - r.q i‖ ≤ allowance.q

structure Bounds : Prop where
  g : ∀ i, ‖r.g i‖ ≤ 1.97
  h : ∀ i, ‖r.h i‖ ≤ 2.9
  q : ∀ i, ‖r.q i‖ ≤ 0.5349

private def sample {Y : Type} [NormedAddCommGroup Y] (u v : Y)
    {lo d hi : ℝ} (hu : ‖u‖ ≤ lo) (hv : ‖v-u‖ ≤ d) (slack : lo + d ≤ hi) :
    Sample Y hi d where
  poly := u
  field := v
  old := by linarith only [hu,slack,(norm_nonneg _).trans hv]
  new := by linarith only [hu,hv,slack,abs_le.mp (abs_norm_sub_norm_le v u) |>.2]
  close := hv

def seed (a : r.Bounds) (b : r.Near t) (size : 0.06252 ≤ Cub.actual.q) : Seed μ := by
  have he := (allowance.bounds size).1
  have hf := (allowance.bounds size).2.1
  have hq := (allowance.bounds size).2.2.1
  exact ⟨fun i => sample _ _ (a.g i) (b.g i) (by linarith only [hf]),
    fun i => sample _ _ (a.h i) (b.h i) (by linarith only [he]),
    fun i => sample _ _ (a.q i) (b.q i) (by linarith only [hq])⟩

theorem laws (a : r.Bounds) (b : r.Near t) (size : 0.06252 ≤ Cub.actual.q)
    {g : Frame μ} (p : r.Law g) (c : t.Law g) : (r.seed t a b size).Law g := by
  intro i
  cases i
  · exact p
  · exact c

#print axioms seed
#print axioms laws
end Raw
end
end Bolza.Moment
