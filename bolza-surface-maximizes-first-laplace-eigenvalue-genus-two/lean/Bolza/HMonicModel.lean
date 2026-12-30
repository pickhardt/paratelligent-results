import HMonicSpan
import GMonic
import RealQuadratic

/-! # The monic products give the spectral period model

Use the three products on the monic curve with their original
Hermitian metric. The frame rotation transports them to six real
weak solutions. The genus-two dimension formula identifies their
span with the full kernel, so every weak solution has an analytic
representative.

There are two entry points for the dimension theorem. One uses
the analytic section space and a separate regularity theorem. The
other uses the Hodge dimension of the weak kernel directly.
-/
namespace Bolza.Geo.MonicFrames
open MeasureTheory PeriodSym.Curve Quasi Quasi.Weight Poincare.Center Filter Topology
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 22000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} {μ : Measure X} {ρ : Point → ℝ}
    {d : MonicDisks ρ} (k : MonicFrames c μ d) (a : ProductMetric ρ)

theorem pairing (u v : a.Q) :
    ⟪u,v⟫_ℂ = ∫ x, star (a.quadratic.value (k.point x) u) *
      a.quadratic.value (k.point x) v ∂μ := by
  have g : Measurable (fun y => star (a.quadratic.value y u) * a.quadratic.value y v) :=
    (continuous_star.measurable.comp (a.quadratic.value_measurable u)).mul
      (a.quadratic.value_measurable v)
  have e := integral_map k.measure.measurable.aemeasurable
    (g.aestronglyMeasurable (μ := Measure.map k.point μ))
  rw [k.measure.map_eq] at e
  exact (a.quadratic.hermitian u v).trans e

variable [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

def sectionValue (u : a.Q) : L μ := (section_mem m μ (k.analytic a u)).toLp _

theorem section_ae (u : a.Q) : (k.sectionValue a m u : X → ℂ) =ᵐ[μ] k.rotated a u :=
  (section_mem m μ (k.analytic a u)).coeFn_toLp

def monicMap : a.Q →ₗ[ℝ] L μ where
  toFun := k.sectionValue a m
  map_add' u v := by
    apply Lp.ext
    filter_upwards [k.section_ae a m (u+v),k.section_ae a m u,k.section_ae a m v,
      Lp.coeFn_add (k.sectionValue a m u) (k.sectionValue a m v)] with x r s t e
    rw [r,e,Pi.add_apply,s,t,rotated,rotated,rotated,map_add,Pi.add_apply,mul_add]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [k.section_ae a m (r • u),k.section_ae a m u,
      Lp.coeFn_smul r (k.sectionValue a m u)] with x b h e
    change k.sectionValue a m (r • u) x = (r • k.sectionValue a m u : L μ) x
    rw [b,e,Pi.smul_apply,h,rotated,rotated,map_smul,Pi.smul_apply,mul_smul_comm]

theorem monicMap_injective : Function.Injective (k.monicMap a m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  have z : ∀ᵐ x ∂μ, a.quadratic.value (k.point x) u = 0 := by
    have e := k.section_ae a m u
    change k.sectionValue a m u = 0 at h
    rw [h] at e
    filter_upwards [e,Lp.coeFn_zero ℂ 2 μ] with x g j
    rw [j,rotated] at g
    have n := inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mp ((k.unit x).trans_ne one_ne_zero)))
    exact star_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left n)
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [k.pairing a]
  apply integral_eq_zero_of_ae
  filter_upwards [z] with x e
  simp [e]

theorem monic_rank : Module.finrank ℝ (LinearMap.range (k.monicMap a m)) = 6 := by
  rw [LinearMap.finrank_range_of_inj (k.monicMap_injective a m),
    ← Module.finrank_mul_finrank ℝ ℂ a.Q,Complex.finrank_real_complex,a.rank]

theorem monic_le : LinearMap.range (k.monicMap a m) ≤ analyticSpan c μ := by
  rintro _ ⟨u,rfl⟩
  exact Submodule.subset_span ⟨k.rotated a u,k.section_ae a m u,k.analytic a u⟩

theorem complete_range {V : Submodule ℝ (L μ)}
    (inc : analyticSpan c μ ≤ V) (rank : Module.finrank ℝ V = 6) :
    LinearMap.range (k.monicMap a m) = V := by
  letI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [rank]; norm_num)
  exact Submodule.eq_of_le_of_finrank_eq ((k.monic_le a m).trans inc)
    ((k.monic_rank a m).trans rank.symm)

def ofRank (rank : Module.finrank ℝ (analyticSpan c μ) = 6) :
    AnalyticModel c μ a.Q where
  value x := a.quadratic.value (k.point x)
  rank := a.rank
  hermitian := k.pairing a
  frame x := (k.w x ^ 2)⁻¹
  unit x := by rw [norm_inv,norm_pow,k.unit,one_pow,inv_one]
  measurable u := section_measurable m (k.analytic a u)
  analytic u := k.analytic a u
  full v h := by
    have mem := section_mem m μ h
    have hv : mem.toLp v ∈ analyticSpan c μ :=
      Submodule.subset_span ⟨v,mem.coeFn_toLp,h⟩
    rw [← k.complete_range a m le_rfl rank] at hv
    obtain ⟨u,hu⟩ := hv
    have e := k.section_ae a m u
    change k.sectionValue a m u = mem.toLp v at hu
    rw [hu] at e
    exact ⟨u,mem.coeFn_toLp.symm.trans e⟩

variable (s : Stokes c μ)
    (rank : Module.finrank ℝ ((canonical c μ).core s).diskTests.toLowering.harmonic = 6)

include k a m rank in
theorem analytic_rank : Module.finrank ℝ (analyticSpan c μ) = 6 := by
  have e := k.complete_range a m (analytic_le s) rank
  have h := le_antisymm (k.monic_le a m) (e.symm ▸ analytic_le s)
  exact h ▸ k.monic_rank a m

include k a m in
theorem weak_rank
    (upper : Module.rank ℝ ((canonical c μ).core s).diskTests.toLowering.harmonic ≤ 6) :
    Module.finrank ℝ ((canonical c μ).core s).diskTests.toLowering.harmonic = 6 :=
  rank_from_six ((k.monic_le a m).trans (analytic_le s)) (k.monic_rank a m) upper

def model : AnalyticModel c μ a.Q :=
  k.ofRank a m (k.analytic_rank a m s rank)

include k a m rank in
theorem regular : AnalyticModel.Weyl ((canonical c μ).core s) := by
  intro u hu
  rw [← k.complete_range a m (analytic_le s) rank] at hu
  obtain ⟨y,rfl⟩ := hu
  exact ⟨k.rotated a y,k.section_ae a m y,k.analytic a y⟩

theorem model_eval (y : a.Q) : (k.model a m s rank).eval y = k.rotated a y := rfl

#print axioms pairing
#print axioms monic_rank
#print axioms ofRank
#print axioms weak_rank
#print axioms model
#print axioms regular
end
end Bolza.Geo.MonicFrames
