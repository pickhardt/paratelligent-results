import WActionRead
import WStokesCenter

/-! # Measurability of frame rotations

To measure a relative rotation, take a short displacement in the
parameter disk and a displacement of the same size in the centered
chart. Their readouts use the same auxiliary frame, so the ratio
removes that frame. At each base point the resulting expression is
eventually the desired phase.
-/
namespace Bolza.Poincare.Center
open MeasureTheory Filter Topology Tube Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X → ℂ → X} (c : Centered p) (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

include c m in
theorem measurable_rotation {Y : Type} [MeasurableSpace Y]
    {S : Set Y} (ms : MeasurableSet S) {b : Y → ℂ} (mb : Measurable b)
    {f : Y → X} (mf : Measurable f) (r : Y → ℂ) (move : ℂ → Y → X)
    (mm : ∀ᶠ t in 𝓝 (0:ℂ), Measurable (move t))
    (inside : ∀ y ∈ S, b y ∈ ball (0:ℂ) 1)
    (eq : ∀ y ∈ S, ∀ᶠ t in 𝓝 (0:ℂ), move t y = p (f y) (shift (b y) (r y) (b y + t))) :
    Measurable (S.indicator r) := by
  classical
  obtain ⟨D,md,read⟩ := c.read_displacement
  let R (t : ℂ) := S.indicator (fun y =>
    D (f y,move t y) * (1-star (b y)*(b y+t)) / D (f y,p (f y) t))
  have mr : ∀ᶠ t in 𝓝 (0:ℂ), Measurable (R t) := by
    filter_upwards [m,mm] with t mt mt'
    have den : Measurable (fun y => (1:ℂ)-star (b y)*(b y+t)) :=
      measurable_const.sub ((Complex.continuous_conj.measurable.comp mb).mul
        (mb.add measurable_const))
    exact (((md.comp (mf.prodMk mt')).mul den).div
      (md.comp (mf.prodMk (mt.comp mf)))).indicator ms
  let U (t : ℂ) := if Measurable (R t) then R t else fun _ => (0:ℂ)
  have mu (t : ℂ) : Measurable (U t) := by
    unfold U
    split
    · assumption
    · exact measurable_const
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℂ)) mu
  refine Tendsto.congr' (f₁ := R) ?_ ?_
  · filter_upwards [mr.filter_mono nhdsWithin_le_nhds] with t mt
    exact (if_pos mt).symm
  rw [tendsto_pi_nhds]
  intro y
  refine tendsto_const_nhds.congr' ?_
  by_cases hy : y ∈ S
  · obtain ⟨s,ns,h⟩ := read (f y)
    have by' := inside y hy
    have add : Tendsto (fun t : ℂ => b y + t) (𝓝 0) (𝓝 (b y)) := by
      simpa using (continuousAt_id (x:=(0:ℂ))).const_add (b y)
    have local_shift : Tendsto (shift (b y) (r y)) (𝓝 (b y)) (𝓝 0) := by
      have a : ContinuousAt (shift (b y) (r y)) (b y) :=
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (shift_denom by' by')))
      simpa only [shift_zero] using a.tendsto
    have good := (local_shift.comp add).eventually h
    have small := add.eventually (isOpen_ball.mem_nhds by')
    filter_upwards [(eq y hy).filter_mono nhdsWithin_le_nhds,h.filter_mono nhdsWithin_le_nhds,
      good.filter_mono nhdsWithin_le_nhds,small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t ht ht' hs hb nt
    change t ≠ 0 at nt
    change D (f y,p (f y) (shift (b y) (r y) (b y + t))) =
      s * shift (b y) (r y) (b y + t) at hs
    dsimp only [R]
    rw [indicator_of_mem hy,indicator_of_mem hy,ht,hs,ht',eq_div_iff (mul_ne_zero ns nt),
      shift,add_sub_cancel_left, mul_assoc s, mul_assoc (r y),div_mul_cancel₀ _ (shift_denom by' hb)]
    ring
  · filter_upwards with t
    simp only [R,indicator_of_not_mem hy]

include m in
theorem phase_measurable : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => phase c x z) := by
  filter_upwards [m,m.eventually_nhds,ball_mem_nhds (0:ℂ) one_pos] with z mz m' hz
  have add : Tendsto (fun t : ℂ => z+t) (𝓝 0) (𝓝 z) := by
    simpa using (continuousAt_id (x:=(0:ℂ))).const_add z
  have a := measurable_rotation c m MeasurableSet.univ (measurable_const (a:=z)) mz
    (fun x => phase c x z) (fun t x => p x (z+t)) (add.eventually m') (fun _ _ => hz)
    (by
      intro x _
      filter_upwards [add.eventually (isOpen_ball.mem_nhds hz)] with t ht
      exact (change c x hz ht).symm)
  simpa only [indicator_univ] using a

#print axioms measurable_rotation
#print axioms phase_measurable
end
end Bolza.Poincare.Center
