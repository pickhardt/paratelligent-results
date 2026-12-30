import ADomain

/-! The input to the outer argument does not include a collar mass
bound, a gradient bound, any weighted Parseval formula or the assumption
that the width 1.48 collars are embedded. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Klein.Stability.Symmetry WolpertData
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000

variable {t L : ℝ}

/-- First variations and the isometry action on tangent vectors. -/
structure Variations (a : Fields t L) (y : ℕ → ℝ) where
  v : Space
  norm : dot v v = t^2
  grad : ℕ → Space
  variation : ∀ i ∈ range 21, y i = dot (grad i) v
  f : ℕ → a.Ω → ℝ
  integrable : ∀ i ∈ range 21, Integrable (f i) a.μ
  nonneg : ∀ i ∈ range 21, ∀ p, 0 ≤ f i p
  mass : ∀ i ∈ range 21, (∫ p, f i p ∂a.μ) = dot (grad i) (grad i)
  form : ∀ i ∈ range 21, Flat (a.lifts i) (f i)
  self : ∀ i (hi : i ∈ range 21), dot (grad i) (grad i) =
    ∫ s, ((form i hi).F 0 s).re ∂arc L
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

def Variations.wolpert {a : Fields t L} {y : ℕ → ℝ} (d : Variations a y) :
    Wolpert t y where
  v := d.v
  norm := d.norm
  grad := d.grad
  variation := d.variation
  L := L
  z := a.origin
  regular := a.reference
  modes i hi := (d.form i hi).gradient a.reference (d.integrable i hi)
    (d.nonneg i hi) (d.mass i hi) (d.self i hi)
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

/-- The regular surface, its tangent direction and the periods of its
markings after deformation. -/
structure Deformation (t L : ℝ) (x : Box.Point) where
  a : Fields t L
  X : ℕ → ℝ → ℝ
  Y : ℕ → ℝ → ℝ
  smooth : ∀ i ∈ range 21, ContinuousOn (X i) (Set.Icc 0 L) ∧ ContinuousOn (Y i) (Set.Icc 0 L)
  frame : ∀ i ∈ range 21, ∀ s ∈ Set.Icc 0 L, X i s^2 + Y i s^2 =
    a.e ((a.lifts i).proj (point s 0))
  variations : Variations a (fun i => ∫ s, X i s ∂arc L)
  period : ∀ i ∈ range 21, Period L (X i) (Y i) (a.surface.u i) x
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
      X (perm g i) (parameter g i s)^2 + Y (perm g i) (parameter g i s)^2

def Deformation.annulus {x : Box.Point} (d : Deformation t L x) :
    Annulus t L x where
  surface := d.a.surface
  X := d.X
  Y := d.Y
  regular := d.smooth
  frame := d.frame
  variation := d.variations.wolpert
  period := d.period
  core := {
    pos := d.a.surface.hL
    rotation := d.rotation
    basis := d.basis
    regular := d.regular
    localChart := d.localChart
    perm := d.perm
    parameter := d.parameter
    isometry := d.isometry
    along := d.along
    collars := fun i hi => (d.a.flat i hi).modes d.a.reference d.a.ie
      d.a.surface.positive d.a.mass (d.frame i hi)
  }

#print axioms Deformation.annulus
end
end Klein.Core.Cylinder
