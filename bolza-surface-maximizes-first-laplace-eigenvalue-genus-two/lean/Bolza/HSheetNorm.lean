import HSheet

/-! The scale is continuous at every ordinary affine point. Thus even
if no measurable tangent frames are specified on the curve, the
absolute value required by the sheet formula is measurable. -/
namespace Bolza.Crossing.Uniformized
open MeasureTheory Filter Topology Metric Set Stereo
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Geo.Moduli} (M : Uniformized X) {t : M.Y.Curve → ℂ}

theorem sheet_abs (h : M.SheetCharts t) {x : M.Y.Curve} {Z y : ℂ → ℂ} {z : ℂ}
    (b : Z z ∈ ball (0:ℂ) 1) (d : DifferentiableAt ℂ Z z) (c : ContinuousAt y z)
    (n : y z ≠ 0) (r : ∀ᶠ v in 𝓝 z, y v^2 = M.Y.f v)
    (e : ∀ᶠ v in 𝓝 z, M.cover x (Z v) = M.Y.aff (v,y v)) :
    ‖t (M.Y.aff (z,y z))‖ = (2 * (‖deriv Z z‖ / (1 - ‖Z z‖^2)))⁻¹ := by
  obtain ⟨D,g,a,o,_,w,ag,q,rg,eg⟩ := h z (y z) r.self_of_nhds n
  have same := Sheet.root_unique ag.continuousAt c q n rg r
  have A : ∀ᶠ v in 𝓝 z, M.cover (M.cover x (Z z)) (D v) = M.cover x (Z v) := by
    filter_upwards [same,eg,e] with v hv ka kb
    rw [e.self_of_nhds,ka,hv,kb]
  rw [w,norm_inv,norm_mul,Complex.norm_ofNat,
    Sheet.germ_scale M.centered b d a.differentiableAt o A]

theorem norm_continuous_regular (h : M.SheetCharts t) (z w : ℂ)
    (r : w^2 = M.Y.f z) (n : w ≠ 0) :
    ContinuousAt (fun x => ‖t x‖) (M.Y.aff (z,w)) := by
  obtain ⟨Z,y,az,o,dz,_,ay,ey,ry,e⟩ := h z w r n
  have ny := ey.trans_ne n
  let F := fun q : ℂ => (2 * (‖deriv Z q‖ / (1 - ‖Z q‖^2)))⁻¹
  let G := fun q : ℂ => M.Y.aff (q,y q)
  have eq : (fun q => ‖t (G q)‖) =ᶠ[𝓝 z] F := by
    have b : Z z ∈ ball (0:ℂ) 1 := by rw [o]; exact mem_ball_self one_pos
    filter_upwards [az.continuousAt.eventually (isOpen_ball.eventually_mem b),
      az.eventually_analyticAt,ay.eventually_continuousAt,ay.continuousAt.eventually_ne ny,
      eventually_eventually_nhds.mpr ry,eventually_eventually_nhds.mpr e]
      with q hq a c u sq k
    exact M.sheet_abs h hq a.differentiableAt c u sq k
  have f : ContinuousAt F z := by
    have cd := az.deriv.continuousAt.norm
    have ct : ContinuousAt (fun q => 1 - ‖Z q‖^2) z :=
      continuousAt_const.sub (az.continuousAt.norm.pow 2)
    apply (continuousAt_const.mul (cd.div ct (by simp [o]))).inv₀
    simp [o,dz]
  have cont : ContinuousAt (fun q => ‖t (G q)‖) z := f.congr eq.symm
  rw [← ey]
  intro V hV
  let S := (fun q => ‖t (G q)‖) ⁻¹' V ∩ {q | y q ^ 2 = M.Y.f q}
  have ms : S ∈ 𝓝 z := inter_mem (cont hV) ry
  apply mem_of_superset (Sheet.graph_nhds (Y:=M.Y) ms ay.continuousAt ny (fun _ a => a.2))
  rintro _ ⟨q,hq,rfl⟩
  exact hq.1

theorem sheet_norm_measurable (h : M.SheetCharts t) : Measurable (fun x => ‖t x‖) := by
  let S := {z | M.Y.f z = 0}
  have fs : S.Finite := (M.Y.horner.count M.Y.simple).1
  let E := insert (none : M.Y.Curve) ((fun z => M.Y.aff (z,0)) '' S)
  have fin : E.Finite := (fs.image _).insert _
  apply measurable_of_measurable_on_compl_finite E fin
  apply Continuous.measurable
  apply continuousOn_iff_continuous_restrict.mp
  rintro (_|⟨⟨z,w⟩,a⟩) hx
  · exact (hx (mem_insert _ _)).elim
  · change w^2 = M.Y.f z at a
    have he := M.Y.aff_eq (z,w) a
    have n : w ≠ 0 := by
      intro e
      apply hx
      apply mem_insert_of_mem
      exact ⟨z,by change M.Y.f z = 0; rw [← a,e];norm_num,by rw [← e];exact he⟩
    rw [← he]
    exact (M.norm_continuous_regular h z w a n).continuousWithinAt

theorem sheetMeasure_of_charts (h : M.SheetCharts t) : M.ν = Stereo.sheetMeasure t :=
  M.sheetMeasure_eq t (M.sheet_norm_measurable h) h

def canonicalSheets (h : M.SheetCharts t) : Stereo.Sheets M.ν :=
  M.sheets_of_charts t (M.sheet_norm_measurable h) h

open ChartTensor

/-- The area law now requires only the basis and the regular jet formula,
together with the local inverse disk coordinates supplying their scale. -/
theorem monic_of_charts (h : M.SheetCharts t) {P : JetPair M.ν}
    {A : Frame} {C : Change} (a : Compatible A C)
    (m : ∀ i, Measurable (P.u i 0)) (m₁ : ∀ i, Measurable (P.u i 1))
    (jets : ∀ z w, w^2 = M.Y.f z → w ≠ 0 →
      ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → P.u α r (M.Y.aff (z,w)) =
        t (M.Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z) :
    Nonempty (Stereo.MonicArea P A) := by
  haveI := M.diffuse
  exact (M.canonicalSheets h).toMonic a m m₁ jets

#print axioms monic_of_charts
#print axioms sheet_norm_measurable
#print axioms sheetMeasure_of_charts
#print axioms canonicalSheets
end
end Bolza.Crossing.Uniformized
