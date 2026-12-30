import NFlat
import AAnnulus

/-! # The deformation hypotheses in terms of quadratic differentials
The same data as `Deformation`, except that each Fourier package is replaced by
the quadratic differential it comes from. The self pairing of a length gradient
is the usual integral of Re φ dz² along the axis. The traces X and Y on the
curves are the real and imaginary part of φ dz², so they are not extra data. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set Klein.Stability.Symmetry WolpertData
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000

structure HarmonicFields (t L : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  lifts : ℕ → Lift L μ
  v : Ω → ℝ
  Z : Ω → ℝ
  e : Ω → ℝ
  g : Ω → ℝ
  h : Ω → ℝ
  /-- Pointwise energy pairings A(∇v,∇v), A(∇v,∇Z) and ⟨∇v,∇Z⟩. -/
  U : Ω → ℝ
  A : Ω → ℝ
  D : Ω → ℝ
  ht : 0 ≤ t
  hu : t ≤ 0.14
  origin : Box.Point
  reference : Box.Reference L origin
  along : ∀ i ∈ range 21, ContinuousOn (fun s => v ((lifts i).proj (point s 0))) (Icc 0 L)
  orbit : Orbit t
  row : Ω → SixVector
  base : ∀ p, e p = orbit.translate row 0 p
  localChart : ∀ p x, Stability.Centered (evaluate (row p) x) (√(sqSize x))
  mass : (∫ p, e p ∂μ) = t^2
  lower : ∃ p, (∀ x, v p ≤ v x) ∧ 0 ≤ reaction (e p) (v p)
  upper : ∃ p, (∀ x, v x ≤ v p) ∧ reaction (e p) (v p) ≤ 0
  elliptic : ∀ p, (1-sqrt (e p))*(g p)^2 ≤ (1+sqrt (e p))*U p
  distortion : ∀ p, (1-sqrt (e p))^2 * (D p - A p)^2 ≤ 4*(g p)^2*(e p*(h p)^2)
  weakU : (∫ p, U p ∂μ) + (∫ p, reaction (e p) (v p) * v p ∂μ) = 0
  weakZ : (∫ p, A p ∂μ) + (∫ p, reaction (e p) (v p) * Z p ∂μ) = 0
  source : (∑ i ∈ range 21, (∫ s, v ((lifts i).proj (point s 0)) ∂arc L)) =
    (∫ p, D p ∂μ) + 2*(∫ p, v p * Z p ∂μ)
  constant : 2*(∫ p, Z p ∂μ) = ∑ _i ∈ range 21, (∫ _s : ℝ, (1:ℝ) ∂arc L)
  Zpos : ∀ p, 0 ≤ Z p
  iz2 : Integrable (fun p => (Z p)^2) μ
  m : ℕ → ℝ
  tested : ∑ i ∈ range 21, m i = ∫ p, (h p)^2 + 2*(Z p)^2 ∂μ
  up : ∀ i ∈ range 21, WeakTrace (lifts i) (fun p => (h p)^2 + 2*(Z p)^2) (m i) (fun r => r)
  down : ∀ i ∈ range 21, WeakTrace (lifts i) (fun p => (h p)^2 + 2*(Z p)^2) (m i) (fun r => -r)
  form : ∀ i ∈ range 21, Quadratic (lifts i) e
  invariant : ∀ w : Ω → ℝ, w = Z ∨ w = (fun p => (h p)^2) →
    orbit.Integrals μ row e w
  ie : Integrable e μ
  iv : Integrable (fun p => (v p)^2) μ
  iu : Integrable U μ
  ig : Integrable (fun p => (g p)^2) μ
  ia : Integrable A μ
  idot : Integrable D μ
  iz : Integrable Z μ
  ih : Integrable (fun p => (h p)^2) μ
  iw : Integrable (fun p => e p * (h p)^2) μ
  iev : Integrable (fun p => e p * v p) μ
  iez : Integrable (fun p => e p * Z p) μ
  ivz : Integrable (fun p => v p * Z p) μ
  irv : Integrable (fun p => reaction (e p) (v p) * v p) μ
  irz : Integrable (fun p => reaction (e p) (v p) * Z p) μ

attribute [instance] HarmonicFields.meas
variable {t L : ℝ}

theorem reference_pos {x : Box.Point} (r : Box.Reference L x) : 0 < L := by
  linarith only [r.bounds.1]

def HarmonicFields.toFields (a : HarmonicFields t L) : Fields t L where
  Ω := a.Ω
  μ := a.μ
  lifts := a.lifts
  v := a.v
  Z := a.Z
  e := a.e
  g := a.g
  h := a.h
  U := a.U
  A := a.A
  D := a.D
  ht := a.ht
  hu := a.hu
  origin := a.origin
  reference := a.reference
  along := a.along
  orbit := a.orbit
  row := a.row
  base := a.base
  localChart := a.localChart
  mass := a.mass
  lower := a.lower
  upper := a.upper
  elliptic := a.elliptic
  distortion := a.distortion
  weakU := a.weakU
  weakZ := a.weakZ
  source := a.source
  constant := a.constant
  Zpos := a.Zpos
  iz2 := a.iz2
  m := a.m
  tested := a.tested
  up := a.up
  down := a.down
  invariant := a.invariant
  ie := a.ie
  iv := a.iv
  iu := a.iu
  ig := a.ig
  ia := a.ia
  idot := a.idot
  iz := a.iz
  ih := a.ih
  iw := a.iw
  iev := a.iev
  iez := a.iez
  ivz := a.ivz
  irv := a.irv
  irz := a.irz
  flat i hi := (a.form i hi).flat (reference_pos a.reference)

structure HarmonicVariations (a : Fields t L) (y : ℕ → ℝ) where
  v : Space
  norm : dot v v = t^2
  grad : ℕ → Space
  variation : ∀ i ∈ range 21, y i = dot (grad i) v
  f : ℕ → a.Ω → ℝ
  integrable : ∀ i ∈ range 21, Integrable (f i) a.μ
  nonneg : ∀ i ∈ range 21, ∀ p, 0 ≤ f i p
  mass : ∀ i ∈ range 21, (∫ p, f i p ∂a.μ) = dot (grad i) (grad i)
  form : ∀ i ∈ range 21, Quadratic (a.lifts i) (f i)
  self : ∀ i (hi : i ∈ range 21), dot (grad i) (grad i) =
    ∫ s, ((point s 0 : ℂ)^2*(form i hi).φ (point s 0)).re ∂arc L
  sign : ℝ
  orientation : sign = 1 ∨ sign = -1
  crossings : ∀ i ∈ range 21, ∀ j ∈ range 21,
    dot (grad i) (turn (grad j)) = (sign*2*triangleAngle L)*(Darts.cosineEntry i j:ℝ)
  translate : Group → Equiv.Perm Group
  identity : ∀ g, translate g g = 0
  plus : Six (Projective.table translate identity) true
  minus : Six (Projective.table translate identity) false
  act : Act
  equivP : ∀ g i j, combo (plus.R g i) (entriesP grad) j = entriesP grad i (act g j)
  equivQ : ∀ g i j, combo (minus.R g i) (entriesQ grad) j = entriesQ grad i (act g j)

def HarmonicVariations.toVariations {a : Fields t L} {y : ℕ → ℝ}
    (d : HarmonicVariations a y) : Variations a y where
  v := d.v
  norm := d.norm
  grad := d.grad
  variation := d.variation
  f := d.f
  integrable := d.integrable
  nonneg := d.nonneg
  mass := d.mass
  sign := d.sign
  orientation := d.orientation
  crossings := d.crossings
  translate := d.translate
  identity := d.identity
  plus := d.plus
  minus := d.minus
  act := d.act
  equivP := d.equivP
  equivQ := d.equivQ
  form i hi := (d.form i hi).flat (reference_pos a.reference)
  self i hi := by
    rw [d.self i hi]
    apply integral_congr_ae
    filter_upwards with s
    change _ = ((d.form i hi).flatten (s+Strip.Holomorphic.height 0*Complex.I)).re
    rw [Quadratic.flatten,←point_flat,Complex.conj_re]

namespace HarmonicFields
variable (a : HarmonicFields t L)
/-- The real part of φ dz² along the axis of the i-th curve. -/
def X (i : ℕ) (s : ℝ) : ℝ :=
  if h : i ∈ range 21 then ((a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)).re else 0
/-- The imaginary part of φ dz² along the axis of the i-th curve. -/
def Y (i : ℕ) (s : ℝ) : ℝ :=
  if h : i ∈ range 21 then ((a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)).im else 0

theorem smooth (i : ℕ) (h : i ∈ range 21) :
    ContinuousOn (a.X i) (Set.Icc 0 L) ∧ ContinuousOn (a.Y i) (Set.Icc 0 L) := by
  have c := Strip.Holomorphic.line_continuous ((a.form i h).periodic (reference_pos a.reference))
    (Strip.Holomorphic.height_lt 0)
  constructor
  · have e : a.X i = fun s : ℝ => ((a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)).re :=
      funext fun s => by rw [X,dif_pos h]
    rw [e]; exact (Complex.continuous_re.comp c).continuousOn
  · have e : a.Y i = fun s : ℝ => ((a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)).im :=
      funext fun s => by rw [Y,dif_pos h]
    rw [e]; exact (Complex.continuous_im.comp c).continuousOn

theorem frame (i : ℕ) (h : i ∈ range 21) (s : ℝ) (_ : s ∈ Set.Icc 0 L) :
    a.X i s^2 + a.Y i s^2 = a.e ((a.lifts i).proj (point s 0)) := by
  have n := ((a.form i h).flat (reference_pos a.reference)).localNorm 0 s
  change ‖(a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)‖^2 = _ at n
  rw [cosh_zero,one_pow,one_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at n
  rw [←n,X,Y,dif_pos h,dif_pos h]; ring
end HarmonicFields

structure HarmonicDeformation (t L : ℝ) (x : Box.Point) where
  fields : HarmonicFields t L
  variations : HarmonicVariations fields.toFields (fun i => ∫ s, fields.X i s ∂arc L)
  period : ∀ i ∈ range 21, Period L (fields.X i) (fields.Y i) (fields.toFields.surface.u i) x
  rotation : Rotation.Action t
  basis : Fin 21 → ℝ → SixVector
  regular : ∀ i j, ContinuousOn (fun s => basis i s j) (Set.Icc 0 L)
  localChart : ∀ i, ∀ s ∈ Set.Icc 0 L, ∀ y,
    Stability.Centered (evaluate (basis i s) y) (√(sqSize y))
  perm : Fin 168 → Equiv.Perm (Fin 21)
  parameter : Fin 168 → Fin 21 → ℝ ≃ᵐ ℝ
  isometry : ∀ g i, MeasurePreserving (parameter g i) (arc L) (arc L)
  along : ∀ g i, ∀ᵐ s ∂arc L,
    ‖evaluate (basis i s) (rotation.orbit.col g)‖^2 =
      fields.X (perm g i) (parameter g i s)^2 + fields.Y (perm g i) (parameter g i s)^2

def HarmonicDeformation.toDeformation {x : Box.Point} (d : HarmonicDeformation t L x) :
    Deformation t L x where
  a := d.fields.toFields
  variations := d.variations.toVariations
  X := d.fields.X
  Y := d.fields.Y
  smooth := d.fields.smooth
  frame := d.fields.frame
  period := d.period
  rotation := d.rotation
  basis := d.basis
  regular := d.regular
  localChart := d.localChart
  perm := d.perm
  parameter := d.parameter
  isometry := d.isometry
  along := d.along

#print axioms HarmonicDeformation.toDeformation
end
end Klein.Core.Cylinder
