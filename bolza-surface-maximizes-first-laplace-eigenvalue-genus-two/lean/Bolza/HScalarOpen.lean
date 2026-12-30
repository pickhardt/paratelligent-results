import GaussDisk

/-! # The three edges of the reference triangle are negligible

On the nonnegative half-plane each bounding curve is the graph of a
function of the first coordinate. This lets us use ordinary Cartesian
area before passing to the disk density. -/
namespace Bolza.Triangle
open MeasureTheory Set Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem off_graph (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ z ∂(volume : Measure Plane), z.2 ≠ f z.1 := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd
    (hf.comp measurable_fst)).compl).mpr
  exact ae_of_all _ fun x => by simp [ae_iff]

theorem inside_or_outside :
    ∀ᵐ z ∂(volume : Measure Plane), z ∈ T → z ∈ interior T := by
  filter_upwards [off_graph (fun _ => 0) measurable_const,
    off_graph (fun x => b*x) (by fun_prop),
    off_graph (fun x => Real.sqrt (2*x/a-1-x^2)) (by fun_prop)] with z hy hs hc
  rintro ⟨hx,hy',hs',hr,he⟩
  have h : 2*z.1 < a*(1+radiusSq z) := by
    apply he.lt_of_ne
    intro e
    apply hc
    have ha : 0 < a := Real.sqrt_pos.mpr b_bounds.1
    have u : 2*z.1/a-1-z.1^2 = z.2^2 := by
      rw [e,mul_div_cancel_left₀ _ ha.ne',radiusSq]
      ring
    rw [u,Real.sqrt_sq hy']
  let U : Set Plane := {w | 0 < w.1 ∧ 0 < w.2 ∧ w.2 < b*w.1 ∧
    radiusSq w < 1 ∧ 2*w.1 < a*(1+radiusSq w)}
  have o : IsOpen U := by
    unfold U radiusSq
    simp only [setOf_and]
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (o.mem_nhds (show z ∈ U from
    ⟨hx,hy'.lt_of_ne hy.symm,hs'.lt_of_ne hs,hr,h⟩))
  exact fun w hw => ⟨hw.1,hw.2.1.le,hw.2.2.1.le,hw.2.2.2.1,hw.2.2.2.2.le⟩

#print axioms inside_or_outside
end
end Bolza.Triangle
