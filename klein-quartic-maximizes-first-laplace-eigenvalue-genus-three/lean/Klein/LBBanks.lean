import LBJump
import LBArc
import JBBanks
/-! # The two traces of a broken section

In the base triangle i times the Euclidean unit tangent points
outwards on side A, and inwards on B and C. Both trace maps use
the normal directed out of the bright triangle. -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B}

def scale (s : Wall) (y : ℝ) := if s=0 then factor (pt s y) else -factor (pt s y)
def unitScale (s : Wall) (b : Bool) (y : ℝ) := if b then scale s y else 1
def observe (n : Face) (s : Wall) (b : Bool) (y : ℝ) :=
  (unitScale s b y : ℂ) • carrier n (sample s b y)

structure Banks (d : Domain H μ ν) (f : H) where
  edges : Segments ν
  read : H →ₗ[ℝ] B → Vec
  isometry : ∀ z, Integrable (fun p => ‖read z p‖^2) ν ∧
    (∫ p, ‖read z p‖^2 ∂ν) = ‖z‖^2
  first : ∀ b : Bool, ∀ᵐ p ∂ν, read (if b then d.nl f else d.left f) p =
    observe (edges.face p) (edges.wall p) b (edges.y p)
  second : ∀ b : Bool, ∀ᵐ p ∂ν, read (if b then d.nr f else d.right f) p =
    turnBack b (observe (reflect false (edges.wall p) (edges.face p))
      (edges.wall p) b (edges.y p))

namespace Banks
variable {d : Domain H μ ν} {f : H} (a : Banks d f)

theorem pointwise (b : Bool) :
    ∀ᵐ p ∂ν, a.read (discontinuity d.calculus f b) p =
      (unitScale (a.edges.wall p) b (a.edges.y p):ℂ) •
        jump (a.edges.face p) (a.edges.wall p) b (a.edges.y p) := by
  filter_upwards [a.first b,a.second b] with p h k
  have e : discontinuity d.calculus f b =
      (if b then d.nl f else d.left f) - (if b then d.nr f else d.right f) := by
    cases b <;> rfl
  rw [e,map_sub,Pi.sub_apply,h,k]
  cases b <;> simp [observe,jump,turnBack,smul_sub]

def sections : Edges ν d.calculus f where
  circle p := decide (a.edges.wall p = 2)
  y := a.edges.y
  bounds := a.edges.range_y
  metric p := scale (a.edges.wall p) (a.edges.y p)
  disk p := by
    have h := (conformal (a.edges.wall p) _ (a.edges.range_y p)).2
    unfold scale
    split
    · exact h
    · rw [abs_neg]; exact h
  L b p := L (a.edges.wall p) b (a.edges.y p)
  R b p := R (a.edges.wall p) b (a.edges.y p)
  radial b p h i hi := radial_eq _ (of_decide_eq_false h) b _ i (mem_range.mp hi)
  left b p h i _ := by simp only [of_decide_eq_true h,L];rfl
  right b p h i _ := by simp only [of_decide_eq_true h,R];rfl
  int b := by
    refine (a.isometry (discontinuity d.calculus f b)).1.congr ?_
    filter_upwards [a.pointwise b] with p h
    simp only [h,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,jump_sq,unitScale]
  realization b := by
    refine (a.isometry (discontinuity d.calculus f b)).2.symm.trans (integral_congr_ae ?_)
    filter_upwards [a.pointwise b] with p h
    simp only [h,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,jump_sq,unitScale]

#print axioms sections
end Banks

end
end Klein.Stability.Tiles.Atlas

