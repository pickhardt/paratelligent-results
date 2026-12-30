import FSTransport

/-! The Rayleigh bound using only a metric first-order comparison
and a proportionality of measures. -/
namespace Klein.Hexagonal.Stretch
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open scoped ComplexConjugate Topology
variable {u : UpperUniformization} {g : ℝ} {X : Type} [MetricSpace X]
  {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def Proportional (u : UpperUniformization) (m : Faces → ℂ) (w : KleinCurve → ℝ)
    (e : KleinCurve ≃ₜ X) : Prop :=
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  ∃ r : ℝ≥0, 0 < (r : ℝ) ∧ Measure.map e (volumeOn u m w) = r • (μH[2] : Measure X)

theorem upper {e : KleinCurve ≃ₜ X} (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
    (hw : smooth u w) (total : (volumeOn u m w).real univ = 8 * Real.pi)
    (tan : ∀ x, Tangent (adapt s w sm e x)) (area : Proportional u m w e) :
    first X ≤ eigen s m w := by
  borelize X
  letI : CompactSpace KleinCurve := Projectivization.compact
  letI : CompactSpace X := e.compactSpace
  obtain ⟨r,rp,hr⟩ := area
  have integral (q : X → ℝ) (hq : Measurable q) :
      (∫ y, q (e y) ∂volumeOn u m w) = (r : ℝ) * ∫ z, q z ∂μH[2] := by
    rw [← integral_map e.continuous.measurable.aemeasurable hq.aestronglyMeasurable,
      hr,integral_smul_nnreal_measure]
    rfl
  haveI : IsFiniteMeasure (μH[2] : Measure X) := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    intro bad
    have t := integral (fun _ => 1) measurable_const
    rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,total,
      measureReal_def,bad,ENNReal.toReal_top,mul_zero] at t
    exact (mul_pos (by norm_num : (0:ℝ) < 8) Real.pi_pos).ne' t
  obtain ⟨f,hf,hz,hp⟩ := trial s hm sm hw
  unfold eigen firstValue
  refine le_csInf ⟨_,f,hf,hz,hp,rfl⟩ ?_
  rintro _ ⟨F,H,z,p,rfl⟩
  obtain ⟨_,l⟩ := lip tan H
  let t := F ∘ e.symm
  have mean : (∫ y, F y ∂volumeOn u m w) = (r:ℝ) * ∫ y, t y ∂μH[2] := by
    simpa only [t,Function.comp_apply,Homeomorph.symm_apply_apply] using
      integral t l.continuous.measurable
  have mass : (∫ y, F y ^ 2 ∂volumeOn u m w) = (r:ℝ) * ∫ y, t y ^ 2 ∂μH[2] := by
    simpa only [t,Function.comp_apply,Homeomorph.symm_apply_apply] using
      integral (fun y => t y ^ 2) (l.continuous.pow 2).measurable
  have energy : (∫ x, ‖Changed.grad s m w F x‖ ^ 2 ∂frames u m w) =
      (r:ℝ) * ∫ y, slope t y ^ 2 ∂μH[2] := by
    let q := fun y => slope t y ^ 2
    have mq : Measurable q := (slope_measurable l).pow_const 2
    rw [← integral q mq,volumeOn,integral_map (f := fun y => q (e y)) (cont_place u).aemeasurable
      (mq.comp e.continuous.measurable).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (fun a : ℝ => a ^ 2) (change (tan x) H).symm)
  rw [mean] at z
  rw [mass] at p
  rw [energy,mass,mul_div_mul_left _ _ rp.ne']
  exact (of_mean_zero l ((mul_eq_zero.mp z).resolve_left rp.ne')
    (pos_of_mul_pos_right p rp.le)).upper

open MetricComparison CellComparison QuadraticComparison
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Identified (a : Data E (objective basepoint)) (h : E) (p : Marking)
    (r : ‖h‖ ≤ 0.065) : Prop :=
  ∃ (c : Solution a h) (e : KleinCurve ≃ₜ Glued p),
    (∀ x, Tangent (adapt a.scalar c.w (small a h r) e x)) ∧
    Proportional a.quotient (a.use.harmonic.coeff h) c.w e

theorem identified_upper {a : Data E (objective basepoint)} {h : E} {p : Marking}
    {r : ‖h‖ ≤ 0.065} (d : Identified a h p r) : Upper a h (objective (forget p)) := by
  obtain ⟨c,e,tan,area⟩ := d
  exact ⟨c,upper (a.use.harmonic.continuous h) (small a h r) c.regular c.total tan area⟩

#print axioms upper
#print axioms identified_upper
end
end Klein.Hexagonal.Stretch
