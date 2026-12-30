import AFourier
import ASource
import HOuter

/-! Realize the three collar-dependent parts of the annulus on the
same lifts of the reference surface. The weak source, the harmonic
direction and the length gradients all use its ordinary area law. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000

structure Fields (t L : ℝ) where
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
  flat : ∀ i ∈ range 21, Flat (lifts i) e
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

attribute [instance] Fields.meas

variable {t L : ℝ}

def Fields.surface (a : Fields t L) : Conformal t L where
  Ω := a.Ω
  μ := a.μ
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
  path i s := (a.lifts i).proj (point s 0)
  hL := by linarith only [a.reference.bounds.1]
  collars := by
    have k := trace a.reference a.lifts (a.ih.add (a.iz2.const_mul 2))
      (fun p => by dsimp only [Pi.add_apply]; positivity) a.m a.tested a.up a.down
    simp only [Pi.add_apply, integral_add a.ih (a.iz2.const_mul 2), integral_const_mul] at k
    exact k

#print axioms Fields.surface
end
end Klein.Core.Cylinder
