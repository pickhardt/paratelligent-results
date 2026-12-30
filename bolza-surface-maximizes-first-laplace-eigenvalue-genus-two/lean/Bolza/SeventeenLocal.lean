import SeventeenInverse
import SeventeenQuotient

/-! # Local homeomorphism from a positive Fermi metric

At a given point translate the parameter to zero. The metric makes
the transition derivative invertible, so the inverse function theorem
and the centered surface chart supply two partial homeomorphisms.
Restrict their composite to the open germ of the coordinate identity.
-/
namespace Bolza.Tube
open Filter Topology Set
set_option maxHeartbeats 1700000

theorem local_criterion {X : Type} [TopologicalSpace X] {q : ℂ → X} {chart : X → ℂ → X}
    (hc : ∀ x, ∃ U ∈ 𝓝 (0:ℂ), Topology.IsOpenEmbedding (U.restrict (chart x)))
    (h : ∀ w : ℂ, ∃ f : ℂ → ℂ, f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧
      (∃ K : ℝ, 0 < K ∧ ∀ v : ℂ, ‖fderiv ℝ f 0 v‖^2 = K^2 * v.re^2 + R^2 * v.im^2) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), q (w+z) = chart (q w) (f z)) : IsLocalHomeomorph q := by
  apply IsLocalHomeomorph.mk
  intro w
  obtain ⟨f, f0, hf, ⟨K, hk, metric⟩, eq⟩ := h w
  have ch : IsLocalHomeomorphOn (chart (q w)) {(0:ℂ)} := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    rintro _ rfl
    exact hc _
  obtain ⟨c, c0, ce⟩ := ch 0 (mem_singleton _)
  let D := (fderiv ℝ f 0).toLinearMap
  have inj : Function.Injective D := metric_injective hk metric
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective D ⟨inj, LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv
  have df : HasFDerivAt f (e : ℂ →L[ℝ] ℂ) 0 :=
    (hf.differentiableAt le_rfl).hasFDerivAt
  have ds := hf.hasStrictFDerivAt' df le_rfl
  let m := ((Homeomorph.subRight w).toPartialHomeomorph.trans
    (ds.toPartialHomeomorph f)).trans c
  have mw : w ∈ m.source := by
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · change w - w ∈ (ds.toPartialHomeomorph f).source
      rw [sub_self]
      exact ds.mem_toPartialHomeomorph_source
    · change f (w - w) ∈ c.source
      rwa [sub_self, f0]
  let S := {z : ℂ | q z = m z}
  have hs : S ∈ 𝓝 w := by
    have sub : Tendsto (fun z => z - w) (𝓝 w) (𝓝 (0:ℂ)) := by
      simpa only [id_eq, sub_self] using (continuousAt_id (x := w)).sub_const w
    filter_upwards [sub.eventually eq] with z hz
    change q z = c (f (z-w))
    rw [ce, show w + (z-w) = z by ring] at hz
    exact hz
  exact ⟨m.restr S, ⟨mw, mem_interior_iff_mem_nhds.mpr hs⟩,
    fun z hz => (show z ∈ S from interior_subset hz.2)⟩

#print axioms local_criterion
end Bolza.Tube
