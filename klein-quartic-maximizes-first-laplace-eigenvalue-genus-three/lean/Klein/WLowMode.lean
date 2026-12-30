import WCapped

/-! A scalar disk lift determines the whole closed jet. Since the
cutoff is identically one on a neighbourhood of the chambers, the
chosen first derivatives agree even at vertices and boundary points. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Hurwitz DeckFrame
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

private theorem inside_cap (x : Faces) : ‖x.2.val‖ < 0.4 :=
  (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)

private theorem same_first {P : RealField} {v : ℂ → ℝ}
    (e : ∀ (i : Atlas.Face) (z : ℂ), ‖z‖ < 0.4 → P i z = v (place i z))
    (x : Faces) (j : Bool) : rgradient (P x.1) x.2.val j =
      rgradient (v ∘ place x.1) x.2.val j := by
  have c : Continuous (fun t => ‖Jet.along x.2.val j t‖) := by
    unfold Jet.along
    fun_prop
  have d : ∀ᶠ t : ℝ in 𝓝 0, ‖Jet.along x.2.val j t‖ < 0.4 :=
    c.continuousAt.eventually (gt_mem_nhds (by simpa [Jet.along] using inside_cap x))
  unfold rgradient rpartialLine
  apply congrArg (factor x.2.val * ·)
  apply Filter.EventuallyEq.deriv_eq
  exact d.mono fun _ ht => e _ _ ht

theorem Coding.low (c : Coding) (a : Laws) {g : ℝ} (b : Eigenbasis g) (i : ℕ)
    (h : Lift (b.mode i)) : (c.reader a).Regular ((c.system a b).mode i) := by
  obtain ⟨v,dv,inv,m⟩ := h
  obtain ⟨P,hp,e⟩ := capped dv
  obtain ⟨w,jet⟩ := smooth_jet P hp
  have ew : w = b.mode i := by
    apply c.graph.closed_jet
    apply Lp.ext
    filter_upwards [jet.value,m] with x hx hy
    exact hx.trans ((e _ _ (inside_cap x)).trans hy.symm)
  subst w
  have r := c.data a P hp (b.mode i) jet
  exact ⟨v,dv.of_le (by norm_num),inv,
    fun x => (r.value x).trans (e _ _ (inside_cap x)),
    fun x j => (r.first x j).trans (same_first e x j)⟩

#print axioms Coding.low
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
