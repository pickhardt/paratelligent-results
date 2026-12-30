import PBTrace
import QCQuartic
/-! The components of the three differentials are values on the centered disk coordinate vector.
The tile orientation fixes the conjugation in the passage to Beltrami fields. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S}
  {ν : Measure B} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {d : Trivialization μ}

def direct (e : Bool) : ℂ ≃ₗ[ℝ] ℂ :=
  if e then LinearEquiv.refl ℝ ℂ else Complex.conjCLE.toLinearEquiv
def bel (e : Bool) := direct (!e)
theorem direct_value (e : Bool) (z : ℂ) :
    direct e z = if e then z else conj z := by cases e <;> rfl
theorem direct_mul (e : Bool) (u v : ℂ) :
    direct e (u*v) = direct e u * direct e v := by
  cases e <;> simp [direct_value]

abbrev QuadIndex := Fin 6 × Bool
def tag (b : Bool) := if b then Complex.I else 1

def asField (b : Trivialization μ) (v : S → Triple) (i : QuadIndex) (x : S) :=
  bel (b.orientation x) (tag i.2 * productAt (v x) i.1)

theorem read_bel (b : Trivialization μ) (x : S) (z w : ℂ) :
    b.read x z (bel (b.orientation (b.pt x z)) w) = direct (b.orientation x) w := by
  rw [Trivialization.read,bel,direct_value,direct_value]
  cases b.orientation x <;> cases b.orientation (b.pt x z) <;> simp

structure OneForms (d : Trivialization μ) where
  v : S → Triple
  continuous : ∀ i, Continuous (fun x => v x i)
  orientation : Continuous d.orientation
  localForm : S → Fin 3 → ℂ → ℂ
  holo : ∀ x i, DifferentiableOn ℂ (localForm x i) (_root_.Metric.ball 0 1)
  scale : S → ℂ → ℂ
  square : ∀ x z, ‖z‖ < 1 → scale x z ^ 2 = d.factor x z
  change : ∀ x z, ‖z‖ < 1 → ∀ i,
    direct (d.orientation x) (v (d.pt x z) i) = scale x z * localForm x i z

namespace OneForms
variable (u : OneForms d)
theorem mem (i : QuadIndex) : asField d u.v i ∈ harmonicSpace d := by
  refine ⟨?_,fun x => ⟨fun z => direct (d.orientation x) (tag i.2) *
      (u.localForm x (mono i.1).1 z * u.localForm x (mono i.1).2 z),?_,?_⟩⟩
  · have f : Continuous (fun x => tag i.2 * productAt (u.v x) i.1) :=
      continuous_const.mul ((u.continuous _).mul (u.continuous _))
    have cc : Continuous (fun e : Bool => (bel e).toContinuousLinearEquiv.toContinuousLinearMap) :=
      continuous_of_discreteTopology
    exact (cc.comp u.orientation).clm_apply f
  · exact ((u.holo x _).mul (u.holo x _)).const_mul _
  · intro z hz
    rw [asField,read_bel,productAt,direct_mul,direct_mul,u.change x z hz,
      u.change x z hz,← u.square x z hz]
    ring

def field (i : QuadIndex) : harmonicSpace d := ⟨_,u.mem i⟩
def combine (c : QuadIndex → ℝ) := ∑ i, c i • u.field i
def pack (c : QuadIndex → ℝ) (j : Fin 6) : ℂ :=
  (c (j,false) : ℂ) + (c (j,true) : ℂ) * Complex.I

theorem value (c : QuadIndex → ℝ) (x : S) :
    (u.combine c).val x = bel (d.orientation x)
      (∑ j, pack c j * productAt (u.v x) j) := by
  change (∑ i, c i • u.field i : harmonicSpace d).val x = _
  rw [Submodule.coe_sum,sum_apply]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,field,asField,← map_smul,← map_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [tag,pack,if_true,Bool.false_eq_true,if_false,Complex.real_smul]
  ring
#print axioms value
end OneForms
end
end Klein.Stability.Tiles.Triangulation
