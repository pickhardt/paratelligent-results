import XDisk
/-! At either endpoint the one-sided arclength derivative determines
the full derivative of the smooth map. A quarter turn then determines
the normal on the same lift. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

def corePoint (n : ℕ) (y : ℝ) : StripPoint := (station n y,0)

theorem core_diff (n : ℕ) (y : ℝ) (hy : y ∈ Atlas.interval) :
    HasDerivAt (corePoint n) ((Glass.turn (backwards n) * Glass.jac (path n) y) • sx) y := by
  simpa [corePoint,station,sx,Prod.smul_mk] using
    (pos_diff (path n) (backwards n) (mark n) y hy).prodMk (hasDerivAt_const y (0:ℝ))

theorem core_tangent (n : ℕ) (y : ℝ) (hy : y ∈ Atlas.interval) {φ : StripPoint → ℂ}
    (d : DifferentiableAt ℝ φ (corePoint n y))
    (a : ∀ t ∈ Atlas.interval, φ (corePoint n t) = pt (pathWall n) t) :
    fderiv ℝ φ (corePoint n y) sx =
      (Glass.turn (backwards n) * Glass.gauge (path n) y) • unitDir (pathWall n) false y := by
  have k := d.hasFDerivAt.comp_hasDerivAt y (core_diff n y hy)
  have u : UniqueDiffWithinAt ℝ Atlas.interval y :=
    uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1) y hy
  have t := (k.hasDerivWithinAt.congr (fun z hz => (a z hz).symm) (a y hy).symm).derivWithin u
  replace t := t.symm.trans ((pt_arc (path n) y hy).hasDerivWithinAt.derivWithin u)
  rw [map_smul] at t
  have p := (jac_pos (path n) y hy).ne'
  have nz : Glass.turn (backwards n) * Glass.jac (path n) y ≠ 0 := by
    cases backwards n <;> simp [Glass.turn,p]
  apply smul_right_injective ℂ nz
  dsimp only
  rw [t,smul_smul]
  unfold pathWall
  cases backwards n <;> simp [Glass.turn]

theorem core_chart (q : Tube) (n : ℕ) (hn : n < 18) :
    ∃ φ : StripPoint → ℂ, (∀ x, DifferentiableAt ℝ φ x) ∧
    (∀ x, ‖φ x‖ < 1 ∧ Related gamma (q.F x) (place (pathFace n) (φ x))) ∧
    (∀ y ∈ Atlas.interval, φ (corePoint n y) = pt (pathWall n) y) ∧
    ∀ y ∈ Atlas.interval, ∀ b : Bool, fderiv ℝ φ (corePoint n y) (if b then sy else sx) =
      (Glass.turn (backwards n) * Glass.gauge (path n) y) • unitDir (pathWall n) b y := by
  obtain ⟨p,hp,e⟩ := q.axis n hn
  obtain ⟨t,i,l,r⟩ := prescribed _ (q.inside (corePoint n (-1))) (pathFace n)
    _ (start_inside (pathWall n)) p hp (e _ (by exact ⟨le_rfl,by norm_num⟩))
  rw [item_pos n hn,if_pos rfl] at l
  let φ := t.T ∘ q.F
  have d (x) : DifferentiableAt ℝ φ x :=
    ((t.smooth _ (q.inside x)).comp x q.smooth.contDiffAt).differentiableAt (by norm_num)
  have a (y : ℝ) (hy : y ∈ Atlas.interval) : φ (corePoint n y) = pt (pathWall n) y :=
    r _ (q.inside _) _ ((Atlas.radius _ _ (abs_le.mpr hy)).trans_lt (by norm_num)) (e _ hy)
  refine ⟨φ,d,fun x => ⟨t.maps _ (q.inside x),i ▸ t.relates _ (q.inside x)⟩,a,?_⟩
  intro y hy b
  have j := core_tangent n y hy (d _) a
  cases b
  · exact j
  · let x := corePoint n y
    have cr : fderiv ℝ φ x sy = Complex.I * fderiv ℝ φ x sx := by
      rw [show φ = t.T ∘ q.F from rfl,fderiv_comp x
        ((t.smooth _ (q.inside x)).differentiableAt (by norm_num))
        (q.smooth.differentiable (by norm_num) x),ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply,(q.cr x (path_in_rect n hn y hy)).self_of_nhds,
        t.conformal _ (q.inside x),l,one_smul]
    have quarter (s : Wall) : unitDir s true y = Complex.I * unitDir s false y := by
      fin_cases s <;> simp [unitDir,Column.Slice.mirror,Column.Slice.straight,
        Column.Slice.circular,Column.Slice.line,Column.Slice.arc,Column.Slice.rotate,←mul_assoc]
    change fderiv ℝ φ (corePoint n y) sy = _
    rw [cr,j,quarter,mul_smul_comm]

#print axioms core_chart
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
