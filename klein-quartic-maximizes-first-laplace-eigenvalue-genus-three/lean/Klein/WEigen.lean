import WCapped

/-! In conformal coordinates the connection terms cancel in the trace.
A disk eigenfunction cut off outside the chambers thus gives precisely the
desired L² eigen-equation, including its nonnegative sign convention. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Hurwitz DeckFrame
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

def lapAt (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(factor z)^2 * (rpartialLine false (rpartialLine false f) z +
    rpartialLine true (rpartialLine true f) z)

theorem lapAt_trace (f : ℂ → ℝ) (z : ℂ) :
    -rhessianAt f z false false - rhessianAt f z true true = lapAt f z := by
  simp [rhessianAt,symbol,lapAt]
  ring

private theorem partial_loc {f g : ℂ → ℝ} {r : ℝ} (h : ∀ z, ‖z‖ < r → f z = g z)
    (i : Bool) (z : ℂ) (hz : ‖z‖ < r) : rpartialLine i f z = rpartialLine i g z := by
  have c : Continuous (fun t => ‖Jet.along z i t‖) := by
    unfold Jet.along
    fun_prop
  have d : ∀ᶠ t : ℝ in 𝓝 0, ‖Jet.along z i t‖ < r :=
    c.continuousAt.eventually (gt_mem_nhds (by simpa [Jet.along] using hz))
  unfold rpartialLine
  apply Filter.EventuallyEq.deriv_eq
  exact d.mono fun _ ht => h _ ht

theorem lapAt_loc {f g : ℂ → ℝ} {r : ℝ} (h : ∀ z, ‖z‖ < r → f z = g z)
    (z : ℂ) (hz : ‖z‖ < r) : lapAt f z = lapAt g z := by
  unfold lapAt
  rw [partial_loc (partial_loc h false) false z hz,partial_loc (partial_loc h true) true z hz]

theorem eigen_of_chart {v : ℂ → ℝ} {P : RealField} {l : ℝ}
    (e : ∀ (i : Atlas.Face) (z : ℂ), ‖z‖ < 0.4 → P i z = v (DeckFrame.place i z))
    (a : ∀ (i : Atlas.Face) (z : ℂ), z ∈ Hurwitz.sector →
      lapAt (v ∘ DeckFrame.place i) z = l * v (DeckFrame.place i z))
    (w : D) (j : HasJet P w.val) : delta w.val = l • includeL w := by
  let xx := w.val.2.2.1 false false
  let yy := w.val.2.2.1 true true
  change -xx - yy = l • w.val.1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (-xx) yy,Lp.coeFn_neg xx,Lp.coeFn_smul l w.val.1,
    j.second false false,j.second true true,j.value] with x sub neg smul hxx hyy hv
  have hx : ‖x.2.val‖ < 0.4 := (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)
  have q := lapAt_loc (g:=v ∘ DeckFrame.place x.1) (e x.1) x.2.val hx
  rw [sub,smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg,Pi.neg_apply]
  change -w.val.2.2.1 false false x - w.val.2.2.1 true true x = _
  rw [hxx,hyy,lapAt_trace,q,a _ _ x.2.property,hv,e _ _ hx]

#print axioms lapAt_trace
#print axioms eigen_of_chart
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
