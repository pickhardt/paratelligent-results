import SixteenTransfer
import SeventeenShortest
import Mathlib.MeasureTheory.Function.Jacobian
/-! # The area law from the Euclidean change of variables

An injective source disk identifies a small measurable set with its
preimage. Applying the Jacobian formula on this preimage gives the
target chart integral. Compactness reduces the global equality of
measures to these local ones. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν σ : Measure X} {p r : X → ℂ → X}

private theorem local_ext (a b : Measure X)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ A, MeasurableSet A → A ⊆ U → a A = b A) : a = b := by
  choose U openU eq using h
  have cover : (univ : Set X) ⊆ ⋃ x, interior (U x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (openU x)⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  have aux (J : Finset X) : ∀ A, MeasurableSet A → A ⊆ ⋃ x ∈ J, interior (U x) → a A = b A := by
    classical
    induction J using Finset.induction_on with
    | empty =>
      intro A _ s
      have e : A = ∅ := by simpa using s
      rw [e,measure_empty,measure_empty]
    | @insert x J _ ih =>
      intro A hA s
      have m : MeasurableSet (interior (U x)) := isOpen_interior.measurableSet
      rw [← measure_inter_add_diff A m,← measure_inter_add_diff (μ:=b) A m,
        eq x _ (hA.inter m) (inter_subset_right.trans interior_subset)]
      congr 1
      apply ih _ (hA.diff m)
      rintro y ⟨hy,n⟩
      obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (s hy)
      rcases Finset.mem_insert.mp hz with rfl|k
      · exact (n h).elim
      · exact mem_iUnion₂.mpr ⟨z,k,h⟩
  ext A hA
  exact aux I _ hA ((subset_univ A).trans hI)

omit [BorelSpace X] [CompactSpace X] in
private theorem disk_subst {P R : ℂ → X} (src : Disk.Chart ν P) (tgt : Disk.Chart σ R)
    {D : X → ℝ} (hd : Measurable D) (A : Set X) (hA : MeasurableSet A)
    (T : Set ℂ) (hT : MeasurableSet T) (small : T ⊆ ball (0:ℂ) 1)
    (inj : InjOn P T) (img : P '' T = A)
    (F : ℂ → ℂ) (hf : ∀ z ∈ T, F z ∈ ball (0:ℂ) 1 ∧ R (F z) = P z ∧
      DifferentiableAt ℝ F z ∧
      Disk.den z * D (P z) = |(fderiv ℝ F z).det| * Disk.den (F z)) :
    ν.withDensity (fun y => ENNReal.ofReal (D y)) A = σ A := by
  have hmap : ν.restrict A = Measure.map P
      ((volume.restrict T).withDensity (fun z => ENNReal.ofReal (Disk.den z))) := by
    ext s hs
    have eq : P '' (P ⁻¹' s ∩ T) = s ∩ A := by
      rw [← img]
      ext x
      constructor
      · rintro ⟨z,h,rfl⟩
        exact ⟨h.1,z,h.2,rfl⟩
      · rintro ⟨hx,z,hz,rfl⟩
        exact ⟨z,⟨hx,hz⟩,rfl⟩
    rw [Measure.restrict_apply hs,Measure.map_apply src.meas hs,
      withDensity_apply _ (src.meas hs),Measure.restrict_restrict (src.meas hs),← eq,
      src.area _ ((src.meas hs).inter hT) (inter_subset_right.trans small)
        (inj.mono inter_subset_right)]
  have dd : ∀ z ∈ T, HasFDerivWithinAt F (fderiv ℝ F z) T z :=
    fun z hz => (hf z hz).2.2.1.hasFDerivAt.hasFDerivWithinAt
  have r (z) (hz : z ∈ T) := (hf z hz).2.1
  have ji : InjOn F T := by
    intro z hz w hw e
    apply inj hz hw
    rw [← r _ hz,← r _ hw,e]
  have jr : InjOn R (F '' T) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ e
    exact congrArg F (inj hz hw (by rwa [← r _ hz,← r _ hw]))
  have small' : F '' T ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hf z hz).1
  have img' : R '' (F '' T) = A := by
    rw [Set.image_image,← img]
    exact Set.EqOn.image_eq (fun z hz => r z hz)
  have dh := hd.ennreal_ofReal
  rw [withDensity_apply _ hA,hmap,lintegral_map dh src.meas,
    lintegral_withDensity_eq_lintegral_mul _ Disk.den_meas (g := fun z => ENNReal.ofReal (D (P z))) (dh.comp src.meas)]
  conv_rhs => rw [← img',tgt.area _ (measurable_image_of_fderivWithin hT dd ji) small' jr,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT dd ji]
  refine setLIntegral_congr_fun hT (ae_of_all _ fun z hz => ?_)
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [← ENNReal.ofReal_mul (show 0 ≤ Disk.den z by unfold Disk.den; positivity),
      ← ENNReal.ofReal_mul (abs_nonneg _),(hf z hz).2.2.2]

theorem chart_density (c : Tube.Centered p) (src : ∀ x, Disk.Chart ν (p x))
    (tgt : ∀ x, Disk.Chart σ (r x)) (F : X → ℂ → ℂ)
    {D : X → ℝ} (hd : Measurable D)
    (hf : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), F x z ∈ ball (0:ℂ) 1 ∧ r x (F x z) = p x z ∧
      DifferentiableAt ℝ (F x) z ∧
      Disk.den z * D (p x z) = |(fderiv ℝ (F x) z).det| * Disk.den (F x z)) :
    ν.withDensity (fun y => ENNReal.ofReal (D y)) = σ := by
  apply local_ext
  intro x
  have zero := Metric.mem_ball_self (by norm_num : (0:ℝ) < 1) (x := (0:ℂ))
  obtain ⟨W,hW,j⟩ := c.move.locally_injective c.op x 0 zero
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hW (inter_mem (Metric.isOpen_ball.mem_nhds zero) (hf x)))
  let S := ball (0:ℂ) δ
  have hS : S ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ hδ
  refine ⟨p x '' S,?_,?_⟩
  · simpa only [c.center] using c.move.open_at c.op c.center x 0 zero S hS
  · intro A hA sub
    let T := p x ⁻¹' A ∩ S
    have ht : MeasurableSet T := ((src x).meas hA).inter measurableSet_ball
    have im : p x '' T = A := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz.1
      · intro hy
        obtain ⟨z,hz,rfl⟩ := sub hy
        exact ⟨z,⟨hy,hz⟩,rfl⟩
    exact disk_subst (src x) (tgt x) hd A hA T ht (fun _ z => (h z.2).2.1)
      (j.mono (fun _ z => (h z.2).1)) im (F x) (fun _ z => (h z.2).2.2)

#print axioms chart_density
end
end Bolza.Quasi.Surface
