import NineteenScalar
import TwentyAxesBase

/-! # The normalized scalar fields on the fundamental triangle

The trace of the raw Gram matrix determines the common norm. Passing
the normalization through the three mirror maps therefore introduces
the same scalar in every component. -/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

private theorem common_norm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {v : Fin 3 → K} (h : RawGram v ‖v 0‖)
    (t : (∑ j, ‖v j‖^2) = Cub.I 0) (i : Fin 3) : ‖v i‖ = Cub.actual.f := by
  have g (j : Fin 3) : ‖v j‖^2 = ‖v 0‖^2 := by
    rw [← real_inner_self_eq_norm_sq,h j j,if_pos rfl]
  change ‖v i‖ = Real.sqrt (Cub.I 0 / 3)
  have e : Cub.I 0 / 3 = ‖v i‖^2 := by
    rw [← t,Fin.sum_univ_three,g i,g 1,g 2]
    ring
  rw [e,Real.sqrt_sq (norm_nonneg _)]

include centered in
theorem scalar_raw_norm (i : Fin 3) : ‖q.trials.t.poly i‖ = Cub.actual.f :=
  common_norm (q.input centered).aT.scalar (q.input centered).normT i

theorem scalar_ae : ∀ᵐ z ∂area ν, ∀ i, (q.scalar centered iso i).poly z =
    q.trials.t.poly i z / Cub.actual.f := by
  refine ae_all_iff.mpr fun i => ?_
  rw [q.source centered iso i,q.scalar_raw_norm centered i]
  filter_upwards [Lp.coeFn_smul Cub.actual.f⁻¹ (q.trials.t.poly i)] with z hz
  rw [hz,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem scalar_base : ∀ᵐ x ∂Mirrors.line, ∀ᵐ y ∂Mirrors.line, ∀ i,
    (q.scalar centered iso i).poly
      ((triangleAtlas ν q.res q.lengths q.orbit charts).tiles.atPoint 0 x y) =
        Cub.Trace.T x y i / Cub.actual.f := by
  have e := (triangleAtlas ν q.res q.lengths q.orbit charts).ae 0 (q.scalar_ae centered iso)
  filter_upwards [e,q.trials.baseT] with x hx bx
  filter_upwards [hx,bx] with y hy by'
  intro i
  exact (hy i).trans (congrArg (· / Cub.actual.f) (by' i))

private theorem T_div (i : Fin 3) (v : Fin 3 → ℝ) (a : ℝ) (j : Fin 3) :
    Mirrors.T i v j / a = Mirrors.T i (fun k => v k / a) j := by
  have h := congrFun ((Mirrors.wordLinear Mirrors.linearT [i]).map_smul a⁻¹ v) j
  change Mirrors.T i (a⁻¹ • v) j = (a⁻¹ • Mirrors.T i v) j at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  simp only [div_eq_inv_mul]
  exact h.symm

theorem scalar_law :
    Mirrors.Law q.orbit.mirrors (fun i => (q.scalar centered iso i).poly) Mirrors.T := by
  intro i
  have a := q.scalar_ae centered iso
  filter_upwards [a,(q.orbit.mirrors.mp i).quasiMeasurePreserving.ae a,q.trials.lawT i]
    with z hz hg hw
  intro j
  exact (hg j).trans ((congrArg (· / Cub.actual.f) (hw j)).trans
    ((T_div i _ _ j).trans (congrArg (fun v => Mirrors.T i v j) (funext hz).symm)))

#print axioms scalar_raw_norm
#print axioms scalar_base
#print axioms scalar_law
end
end Bolza.Quasi.Surface.Realization
