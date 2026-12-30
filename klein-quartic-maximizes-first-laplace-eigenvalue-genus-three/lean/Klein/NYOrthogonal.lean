import NCSeed

/-! The harmonic part of a representative is determined by testing
against the twelve normalized fields. Orthogonal remainders disappear
even when they are only integrable. -/
namespace Klein.Stability.Tiles.Triangulation.Seed
open MeasureTheory Finset ComplexTest Symmetry
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 27000

variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g} (d : Seed a)

private theorem split {f h v : S → ℂ} (cf : Continuous f) (ch : Continuous h)
    (cv : Continuous v) : productL μ (fun x => f x + h x) v = productL μ f v + productL μ h v := by
  simp only [productL,inner_add_left]
  exact integral_add ((cf.inner cv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((ch.inner cv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem pairing (y z : Parts) :
    productL μ (d.field y) (d.field z) = dot y.1 z.1 + dot y.2 z.2 := by
  have cp : ∀ z, Continuous (synth d.plus z) := synth_cont d.cp
  have cm : ∀ z, Continuous (synth d.minus z) := synth_cont d.cm
  change productL μ (fun x => synth d.plus y.1 x + synth d.minus y.2 x) (d.field z) = _
  rw [split (cp _) (cm _) (d.continuous_field z), productL.commute (synth d.plus y.1) _,
    productL.commute (synth d.minus y.2) _]
  unfold field
  rw [split (cp _) (cm _) (cp _),split (cp _) (cm _) (cm _)]
  have mp (i j : SixIndex) : productL μ (d.minus i) (d.plus j) = 0 := by
    rw [productL.commute,d.pm]
  rw [two_fields d.cp d.cp,two_fields d.cm d.cp,two_fields d.cp d.cm,two_fields d.cm d.cm]
  simp [d.pp,d.pm,d.mm,mp,dot,mul_ite,mul_comm]

theorem identify {n : ℕ} (p : HolomorphicPeriods n) {y : Parts}
    (h : ∀ z : Parts, 2 * productL μ (d.field y) (d.field z) = Averages.total p.L p.mean z) :
    y = p.periods.tangent := by
  have q (z : Parts) : dot y.1 z.1 + dot y.2 z.2 =
      dot p.periods.tangent.1 z.1 + dot p.periods.tangent.2 z.2 := by
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    rw [← d.pairing,h]
    exact (Averages.duality _ _).symm
  apply Prod.ext
  · funext i
    simpa [dot,Averages.dir,mul_ite] using q (Averages.dir i,0)
  · funext i
    simpa [dot,Averages.dir,mul_ite] using q (0,Averages.dir i)

theorem cancel {m w : S → ℂ} {y : Parts} (hw : Integrable w μ)
    (e : ∀ᵐ x ∂μ, m x = d.field y x + w x)
    (zero : ∀ z : Parts, productL μ w (d.field z) = 0) (z : Parts) :
    productL μ m (d.field z) = productL μ (d.field y) (d.field z) := by
  have c := d.continuous_field z
  have i : Integrable (fun x => ⟪w x,d.field z x⟫) μ := by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    have hc : Continuous (fun q : ℂ × ℂ => ⟪q.1,q.2⟫) := continuous_fst.inner continuous_snd
    apply (hw.norm.mul_const M).mono' (hc.comp_aestronglyMeasurable
      (hw.1.prodMk c.aestronglyMeasurable))
    filter_upwards with x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _ (Set.mem_univ _)) (norm_nonneg _))
  have j : Integrable (fun x => ⟪d.field y x,d.field z x⟫) μ :=
    ((d.continuous_field y).inner c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, ⟪d.field y x,d.field z x⟫ + ⟪w x,d.field z x⟫ ∂μ := by
      apply integral_congr_ae
      filter_upwards [e] with x hx
      rw [hx,inner_add_left]
    _ = _ := by rw [integral_add j i,← productL,← productL,zero,add_zero]

#print axioms identify
#print axioms cancel
end
end Klein.Stability.Tiles.Triangulation.Seed
