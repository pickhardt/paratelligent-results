import WActionRead
import WStokesCenter
import SixteenTransfer

/-! The unit in the change of center is unique. To recover it measurably,
read the displacement of z+t and divide by the readout of the centered t,
then remove the denominator of the disk translation. -/
namespace Bolza.Quasi.Surface.Rows
open MeasureTheory Filter Topology Tube Metric Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {p : X → ℂ → X} (c : Centered p)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem phase_unit (o : X) (z : ℂ) : ‖phase c o z‖ = 1 := by
  by_cases hz : z ∈ ball (0:ℂ) 1
  · exact unit c o hz
  · rw [phase,dif_neg hz,norm_one]

theorem phase_meas (o : X) (a : Measurable (p o))
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z) :
    Measurable (phase c o) := by
  classical
  obtain ⟨D,md,read⟩ := c.read_displacement
  let R (t z : ℂ) := if z ∈ ball (0:ℂ) 1 then
    D (p o z,p o (z+t)) / D (p o z,p (p o z) t) * (1-star z*(z+t)) else 1
  have mr : ∀ᶠ t in 𝓝[≠] (0:ℂ), Measurable (R t) := by
    filter_upwards [m.filter_mono nhdsWithin_le_nhds] with t mt
    have add : Measurable (fun z : ℂ => z+t) := measurable_id.add measurable_const
    exact Measurable.ite measurableSet_ball
      (((md.comp (a.prodMk (a.comp add))).div (md.comp (a.prodMk (mt.comp a)))).mul
       (measurable_const.sub (Complex.continuous_conj.measurable.mul add))) measurable_const
  let S (t : ℂ) := if Measurable (R t) then R t else fun _ => (0:ℂ)
  have ms (t : ℂ) : Measurable (S t) := by
    unfold S
    split
    · assumption
    · exact measurable_const
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℂ)) ms
  refine Tendsto.congr' (f₁ := R) ?_ ?_
  · filter_upwards [mr] with t mt
    exact (if_pos mt).symm
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_const_nhds.congr' ?_
  by_cases hz : z ∈ ball (0:ℂ) 1
  · obtain ⟨s,ns,eq⟩ := read (p o z)
    have add : Tendsto (fun t : ℂ => z+t) (𝓝[≠] 0) (𝓝 z) := by
      simpa using ((continuous_const.add continuous_id).tendsto (0:ℂ) :
        Tendsto (fun t : ℂ => z+t) (𝓝 0) (𝓝 (z+0))).mono_left
        (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
    have move : Tendsto (shift z (phase c o z)) (𝓝 z) (𝓝 0) := by
      simpa only [shift_zero] using
        ((shift_cont hz (unit c o hz)).continuousAt (isOpen_ball.mem_nhds hz)).tendsto
    filter_upwards [add.eventually (isOpen_ball.eventually_mem hz),
      eq.filter_mono nhdsWithin_le_nhds,(move.comp add).eventually eq,self_mem_nhdsWithin]
      with t ht e u n
    change D (p o z,p (p o z) (transition c o z (z+t))) = _ at u
    rw [Poincare.Center.change c o hz ht] at u
    have nt : t ≠ 0 := n
    have den := shift_denom hz ht
    dsimp only [R]
    rw [if_pos hz,e,u]
    simp only [Function.comp_apply,transition,shift,add_sub_cancel_left]
    simp only [Complex.star_def] at den ⊢
    field_simp
    ring
  · exact Eventually.of_forall (fun t => by simp only [R,phase,dif_neg hz,if_neg hz])

#print axioms phase_meas
end
end Bolza.Quasi.Surface.Rows
