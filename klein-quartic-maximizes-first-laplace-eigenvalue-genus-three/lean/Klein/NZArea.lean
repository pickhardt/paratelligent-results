import NYOrthogonal
import NXPairing
/-! Full collars for the period estimate. In signed normal distance
the hyperbolic area contributes cosh r, while the squared coefficient
of a quadratic differential contributes (cosh r)⁻⁴. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Real Finset Set ComplexTest StripField Klein.Core
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} {g : ℝ} {D : Gallery.Readout}

/-- Half-open intervals choose representatives at the cut. -/
def fullRectangle (L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc (-0.98:ℝ) 0.98))

def fullJac (x : ℝ × ℝ) := ENNReal.ofReal (cosh x.2)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [TopologicalSpace S]
  {a : Triangulation H μ ν g}

structure FullStrips (d : Seed a) (M : Glass.Mirrors g D) where
  q : Fin M.count → Parts →ₗ[ℝ] (ℂ → ℂ)
  periodic : ∀ k y, ∀ z ∈ strip, q k y (z+(M.collar k).L) = q k y z
  holo : ∀ k y, DifferentiableOn ℂ (q k y) strip
  region : Fin M.count → Set S
  measurable : ∀ k, MeasurableSet (region k)
  disjoint : Pairwise fun k l => Disjoint (region k) (region l)
  chart : Fin M.count → ℝ × ℝ → S
  regular : ∀ k, AEMeasurable (chart k) ((fullRectangle (M.collar k).L).withDensity fullJac)
  area : ∀ k, Measure.map (chart k) ((fullRectangle (M.collar k).L).withDensity fullJac) =
    μ.restrict (region k)
  transition : ∀ k y, ∀ᵐ x ∂fullRectangle (M.collar k).L,
    ‖d.field y (chart k x)‖ = ‖q k y (flat x.1 x.2)‖ / cosh x.2 ^ 2

namespace FullStrips

theorem weight (r : ℝ) (z : ℂ) :
    cosh r * (‖z‖ / cosh r ^ 2)^2 = modeWeight r * (z.re^2 + z.im^2) := by
  rw [div_pow,Complex.sq_norm,Complex.normSq_apply,modeWeight]
  field_simp
  ring

def integrand {L : ℝ} (p : Parallel L) (x : ℝ × ℝ) :=
  modeWeight x.2 * (p.u x.1 x.2 ^ 2 + p.v x.1 x.2 ^ 2)

theorem fubini {L : ℝ} (h : 0 < L) (p : Parallel L)
    (i : Integrable (integrand p) (fullRectangle L)) :
    (∫ x, integrand p x ∂fullRectangle L) = p.area := by
  rw [fullRectangle,integral_prod_symm _ i]
  simp only [integrand,Parallel.area,Parallel.density,
    intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_of_le (show (-0.98:ℝ) ≤ 0.98 by norm_num),integral_const_mul]

variable [CompactSpace S] [BorelSpace S] {d : Seed a}
  {M : Glass.Mirrors g D} (b : FullStrips d M)

theorem finite (d : Seed a) (y : Parts) :
    Integrable (fun x => ‖d.field y x‖ ^ 2) μ :=
  ((d.continuous_field y).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem piece (k : Fin M.count) (y : Parts) :
    (∫ x in b.region k, ‖d.field y x‖ ^ 2 ∂μ) =
      (profile (b.periodic k y) (b.holo k y)).area := by
  let p := profile (b.periodic k y) (b.holo k y)
  let F := fun x => ‖d.field y x‖ ^ 2
  let m := fullRectangle (M.collar k).L
  have mf : Measurable fullJac := (continuous_cosh.comp continuous_snd).measurable.ennreal_ofReal
  have lt : ∀ᵐ x ∂m, fullJac x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable F (Measure.map (b.chart k) (m.withDensity fullJac)) := by
    rw [b.area]
    exact (finite d y).restrict
  have he : (fun x => (fullJac x).toReal • (F ∘ b.chart k) x) =ᵐ[m] integrand p := by
    filter_upwards [b.transition k y] with x hx
    simp only [fullJac,ENNReal.toReal_ofReal (cosh_pos _).le,smul_eq_mul,
      Function.comp_apply,F,hx,weight]
    rfl
  have hj := (integrable_withDensity_iff_integrable_smul' mf lt).mp
    (hi.comp_aemeasurable (b.regular k))
  rw [← b.area,integral_map (b.regular k) hi.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mf lt]
  exact (integral_congr_ae he).trans (fubini (M.collar k).length p (hj.congr he))

theorem bound (y : Parts) :
    (∑ k, (profile (b.periodic k y) (b.holo k y)).area) ≤
      Symmetry.dot y.1 y.1 + Symmetry.dot y.2 y.2 := by
  rw [← d.pairing,productL]
  simp only [real_inner_self_eq_norm_sq,← b.piece]
  rw [← integral_fintype_iUnion b.measurable b.disjoint (fun _ => (finite d y).integrableOn)]
  exact setIntegral_le_integral (finite d y)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

def periods (length : (∑ k, (M.collar k).L) ≤ 8.72) : HolomorphicPeriods M.count where
  L k := (M.collar k).L
  length := length
  pos k := (M.collar k).length
  q := b.q
  periodic := b.periodic
  holo := b.holo
  disjoint := b.bound

#print axioms periods
end FullStrips
end
end Klein.Stability.Tiles.Triangulation
