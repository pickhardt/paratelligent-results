import HSheetScale

/-! The disk change of variables on a measurable subset of one
graph. Injectivity in the two maps follows by projection back to its
affine argument. -/
namespace Bolza.Crossing.Sheet
open MeasureTheory Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {G : ℂ → X} {Z : ℂ → ℂ} {S : Set ℂ}

theorem disk_integral {D : ℂ → X} (area : Disk.Chart μ D)
    (m : MeasurableSet S) (hg : InjOn G S) (e : ∀ z ∈ S, D (Z z) = G z)
    (b : ∀ z ∈ S, Z z ∈ ball (0:ℂ) 1)
    (d : ∀ z ∈ S, DifferentiableAt ℂ Z z)
    (f : ℂ → ENNReal)
    (a : ∀ z ∈ S, f z = ENNReal.ofReal |(fderiv ℝ Z z).det| *
      ENNReal.ofReal (Disk.den (Z z))) :
    μ (G '' S) = ∫⁻ z in S, f z := by
  have i : InjOn Z S := fun u hu v hv eq =>
    hg hu hv ((e u hu).symm.trans ((congrArg D eq).trans (e v hv)))
  have j : InjOn D (Z '' S) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
    rw [e _ hu,e _ hv] at h
    exact congrArg Z (hg hu hv h)
  have l : ∀ z ∈ S, HasFDerivWithinAt Z (fderiv ℝ Z z) S z :=
    fun z hz => ((d z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have h : G '' S = D '' (Z '' S) := by
    rw [image_image]
    exact image_congr (fun z hz => (e z hz).symm)
  rw [h,area.area _ (measurable_image_of_fderivWithin m l i) (image_subset_iff.mpr b) j,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume m l i]
  exact lintegral_congr_ae ((ae_restrict_mem m).mono (fun z hz => (a z hz).symm))

omit [TopologicalSpace X] in
theorem graph_subset {D : ℂ → X} (md : Measurable D)
    (m : MeasurableSet S) (e : ∀ z ∈ S, D (Z z) = G z)
    (d : ∀ z ∈ S, DifferentiableAt ℂ Z z) {V : Set X} (mV : MeasurableSet V)
    (h : V ⊆ G '' S) :
    ∃ A : Set ℂ, MeasurableSet A ∧ A ⊆ S ∧ G '' A = V := by
  classical
  let K := D ∘ S.piecewise Z (fun _ => 0)
  have ct : ContinuousOn Z S := fun z hz => (d z hz).continuousAt.continuousWithinAt
  have mk : Measurable K := md.comp
    (ct.measurable_piecewise continuousOn_const m)
  have k (z : ℂ) (hz : z ∈ S) : K z = G z := by
    rw [show K z = D (S.piecewise Z (fun _ => 0) z) from rfl,piecewise_eq_of_mem _ _ _ hz,e z hz]
  refine ⟨S ∩ K ⁻¹' V,m.inter (mk mV),inter_subset_left,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,⟨hz,a⟩,rfl⟩
    rw [← k _ hz]
    exact a
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := h hv
    exact ⟨z,⟨hz,show K z ∈ V by rw [k _ hz];exact hv⟩,rfl⟩

#print axioms graph_subset
#print axioms disk_integral
end
end Bolza.Crossing.Sheet
