import RCov
import RCoParam
import RSheet
import RPaCut

/-! # Converting the two-sheet wedge integral to a contour integral

Choose the outer radius small enough that the parameter has a left
inverse and both primitives are valid throughout the annulus. The
Jacobian from the area substitution cancels the change of coframe in
the antiholomorphic coefficient. The radial cutoff formula then gives
the oriented contour integral with its original sign.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Quintic Filter Topology InfinityChart Metric
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 680000
set_option maxRecDepth 16000

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ}

private theorem sheet_support {d : ContDiffBump (0:ℝ)} {α : TangentForm} (i : Fin 2)
    (hs : ∀ r : Point, P (abscissa r) ≠ 0 → anti α r ≠ 0 → ∃ t : ℂ,
      ‖t‖ ∈ Set.Icc d.rIn d.rOut ∧ affineX p t = abscissa r ∧ affineY p t = ordinate r) :
    ∀ x y, y ^ 2 = P x → y ≠ 0 → integrand i α x y ≠ 0 →
      ∃ t ∈ {z : ℂ | ‖z‖ ∈ Set.Icc d.rIn d.rOut}, affineX p t = x ∧ affineY p t = y := by
  intro x y ey hy ne
  have neq : P x ≠ 0 := by rw [← ey]; exact pow_ne_zero 2 hy
  have nz : anti α (basePoint (base.aff (x,y))) ≠ 0 := by
    intro z
    exact ne (by rw [integrand,z,mul_zero])
  rw [basePoint_aff (x,y) ey] at nz
  exact hs (some ⟨x,y,ey⟩) neq nz

private theorem sheet_formula {d : ContDiffBump (0:ℝ)} {α : TangentForm}
    {G : ℂ → ℂ} (i : Fin 2) (t : ℂ)
    (anti_eq : anti α (basePoint (base.aff (affineX p t, affineY p t))) *
        (‖deriv (affineX p) t‖^2 : ℝ) =
        - (Complex.ofReal (deriv (fun s : ℝ => d s) ‖t‖) * (t / (‖t‖:ℂ)) * G t *
          deriv (affineX p) t) / 2) :
    (‖deriv (affineX p) t‖^2 : ℝ) • integrand i α (affineX p t) (affineY p t) =
      Complex.ofReal (deriv (fun s : ℝ => d s) ‖t‖) * t / ‖t‖ * Complex.I *
        (G t * differential p (monic i.val) t) := by
  rw [integrand,Complex.real_smul,mul_comm, mul_assoc,anti_eq,differential]
  ring

theorem small_area (h : LocalParameter p q) {g : Diff}
    {G : ℂ → ℂ} (prim : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      AnalyticAt ℂ G t ∧ HasDerivAt G (differential p g t) t)
    (i : Fin 2) {F : ℂ → ℂ}
    (df : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential p (monic i.val) t) t)
    {C : ℂ} (circle : ∀ᶠ r in 𝓝[>] (0:ℝ), (∮ t in C((0:ℂ),r), F t * differential p g t) = C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ContDiffBump (0:ℝ)) (α : TangentForm), d.rOut < ε →
      (∀ r : Point, P (abscissa r) ≠ 0 → anti α r ≠ 0 → ∃ t : ℂ,
        ‖t‖ ∈ Set.Icc d.rIn d.rOut ∧ affineX p t = abscissa r ∧ affineY p t = ordinate r) →
      (∀ t : ℂ, ‖t‖ ∈ Set.Icc d.rIn d.rOut → t ≠ 0 → AnalyticAt ℂ G t →
        affineY p t ^ 2 = P (affineX p t) →
        anti α (basePoint (base.aff (affineX p t, affineY p t))) *
          (‖deriv (affineX p) t‖^2 : ℝ) =
          - (Complex.ofReal (deriv (fun s : ℝ => d s) ‖t‖) * (t / (‖t‖:ℂ)) * G t *
            deriv (affineX p) t) / 2) →
      sheetInt (integrand i α) → total (integrand i α) = C := by
  have ev := ((param_near h).and (prim.and df))
  have all := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp ev)
  obtain ⟨δ,hd,near⟩ := Metric.mem_nhds_iff.mp all
  obtain ⟨η,he,small⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp circle)
  refine ⟨min δ η,lt_min hd he,?_⟩
  intro d α hε hs hc hint
  let S := {t : ℂ | ‖t‖ ∈ Set.Icc d.rIn d.rOut}
  have nz (t : ℂ) (ht : t ∈ S) : t ≠ 0 := norm_pos_iff.mp (d.rIn_pos.trans_le ht.1)
  have inδ (t : ℂ) (ht : t ∈ S) : t ∈ ball (0:ℂ) δ :=
    mem_ball_zero_iff.mpr (ht.2.trans_lt (lt_min_iff.mp hε).1)
  have data (t : ℂ) (ht : t ∈ S) := (near (inδ t ht)).self_of_nhds (nz t ht)
  have dn (t : ℂ) (ht : t ∈ S) : ∀ᶠ z in 𝓝 t,
      HasDerivAt F (differential p (monic i.val) z) z ∧
      HasDerivAt G (differential p g z) z := by
    filter_upwards [near (inδ t ht),eventually_ne_nhds (nz t ht)] with z hz ez
    exact ⟨(hz ez).2.2,(hz ez).2.1.2⟩
  have cv := annulus_integral d.rIn_pos d.rIn_lt_rOut (affineX p) (affineY p)
    (fun t ht => (data t ht).1.1) (fun t ht => (data t ht).1.2.1)
    (fun t ht => (data t ht).1.2.2.1) (fun t ht => (data t ht).1.2.2.2.1)
    (param_injective (q:=q) fun t ht => (data t ht).1.2.2.2.2)
    (integrand i α) (sheet_support i hs) hint
  have lo : d d.rIn = 1 := d.one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg d.rIn_pos.le])
  have hi : d d.rOut = 0 := d.zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_of_nonneg (d.rIn_pos.trans d.rIn_lt_rOut).le])
  have cc (r : ℝ) (hr : r ∈ Set.Icc d.rIn d.rOut) :
      (∮ t in C((0:ℂ),r), F t * differential p g t) = C := by
    have pr := d.rIn_pos.trans_le hr.1
    apply small _ pr
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg pr.le]
    exact hr.2.trans_lt (lt_min_iff.mp hε).2
  have val := polar_cutoff_parts d.rIn_pos d.rIn_lt_rOut.le d.contDiff lo hi
    (fun t ht => (dn t ht).mono fun _ hh => hh.1)
    (fun t ht => (dn t ht).mono fun _ hh => hh.2) cc
  refine cv.trans (Eq.trans ?_ val)
  refine setIntegral_congr_fun (measurable_norm measurableSet_Icc) ?_
  intro t ht
  exact sheet_formula (d:=d) (G:=G) i t (hc t ht (nz t ht) (data t ht).2.1.1
    (data t ht).1.2.2.1)

#print axioms small_area
end
end Bolza.Geo.Pole
