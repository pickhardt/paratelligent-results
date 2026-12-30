import GeoProducts
import PeriodSymRegular

/-! For a hyperbolic metric on the marked compact curve, every analytic
automorphism is an isometry. The hyperbolic uniqueness input is stated
for arbitrary automorphisms of the two-chart curve. The next construction
applies it to the two specific lifts and verifies their action on the
regular affine fibers, including the conformal derivative factor. -/
namespace Bolza.GeoProducts
open MeasureTheory PeriodSym.Curve
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1100000

def abscissa : Point → ℂ
  | none => 0
  | some p => p.x

def ordinate : Point → ℂ
  | none => 0
  | some p => p.y

theorem curve_eq (p : Point) : ordinate p ^ 2 = P (abscissa p) := by
  cases p with
  | some p => exact p.equation
  | none => norm_num [abscissa,ordinate,P]

def Biholomorphic (g : Point ≃ Point) : Prop :=
  ∀ p, AnalyticLiftAt g p ∧ AnalyticLiftAt g.symm p

/-- The base action in the unbranched coordinate, on both sheets. -/
def Covers (g : Point ≃ Point) (f : ℂ → ℂ) : Prop :=
  ∀ p : Affine, P p.x ≠ 0 → DifferentiableAt ℂ f p.x ∧
    ∃ q : Affine, g (some p) = some q ∧ q.x = f p.x ∧ P q.x ≠ 0

theorem covers_spin : Covers spinLift spin := by
  intro p hp
  obtain ⟨e,h,_⟩ := lift_formula p hp
  refine ⟨?_,turnPoint p,e,h,?_⟩
  · unfold spin; fun_prop
  · rw [h]; exact spin_ne hp

theorem covers_swap : Covers swapLift swap := by
  intro p hp
  obtain ⟨_,_,q,e,h⟩ := lift_formula p hp
  refine ⟨?_,q,e,h,?_⟩
  · exact (((hasDerivAt_id' p.x).add_const 1).div
      ((hasDerivAt_id' p.x).sub_const 1) (regular hp)).differentiableAt
  · rw [h]; exact swap_ne hp

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Uniform (μ : Measure X) where
  mark : X ≃ Point
  ρ : X → ℝ
  positive : ∀ᵐ x ∂μ, 0 < ρ x
  regular : ∀ᵐ x ∂μ, P (abscissa (mark x)) ≠ 0
  invariant : ∀ g : Point ≃ Point, Biholomorphic g → ∃ t : X ≃ᵐ X,
    (∀ x, mark (t x) = g (mark x)) ∧ MeasurePreserving t μ μ ∧
    ∀ f : ℂ → ℂ, Covers g f → ∀ᵐ x ∂μ,
      ρ x = ‖deriv f (abscissa (mark x))‖^2 * ρ (t x)

namespace Uniform
variable (a : Uniform μ)

def u (x : X) := abscissa (a.mark x)
def y (x : X) := ordinate (a.mark x)

theorem equation (x : X) : a.y x ^ 2 = P (a.u x) := curve_eq _

def lift {g : Point ≃ Point} {f : ℂ → ℂ} (hg : Biholomorphic g) (hf : Covers g f) :
    Lift μ a.u a.ρ f where
  move := (a.invariant g hg).choose
  preserves := (a.invariant g hg).choose_spec.2.1
  length := (a.invariant g hg).choose_spec.2.2 f hf
  covers := by
    filter_upwards [a.regular] with x hx
    unfold u
    rw [(a.invariant g hg).choose_spec.1]
    cases e : a.mark x with
    | none => simp [e,abscissa,P] at hx
    | some p =>
      rw [e] at hx
      obtain ⟨_,q,eq,h,_⟩ := hf p hx
      rw [eq]
      exact h

def model {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (c : Pencil Q) (metric : ∀ q r, ⟪q,r⟫_ℂ = ∫ x,
      conj (c.eval (a.u x) q / a.ρ x) * (c.eval (a.u x) r / a.ρ x) ∂μ) : Model μ Q where
  u := a.u
  ρ := a.ρ
  positive := a.positive
  regular := a.regular
  c := c
  metric := metric
  rot := a.lift (fun p => (analytic_lifts p).1) covers_spin
  invol := a.lift (fun p => (analytic_lifts p).2) covers_swap

#print axioms model
end Uniform
end
end Bolza.GeoProducts
