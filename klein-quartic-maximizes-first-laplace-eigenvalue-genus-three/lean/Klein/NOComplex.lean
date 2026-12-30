import NPSeed
import NOFactor
import NOGram
import MBHolomorphic
/-! A single complex six-component seed on the fundamental chamber
produces both real harmonic blocks. Multiplication by i changes
sign in the coordinate system of a reflected chamber. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset ComplexColumn Symmetry.Fano MeasureTheory ComplexTest
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} (a : Triangulation H μ ν g)

def turnSeed {T : Type} (v : SixIndex → T → ℂ) (i : SixIndex) (t : T) := Complex.I * v i t

def light (x : S) := (item (a.chamber.cut x).1).sign
variable (v : SixIndex → a.chamber.T → ℂ)
theorem partner (i : SixIndex) (x : S) :
    a.develop (six false) (turnSeed v) i x =
      (if a.light x then Complex.I else -Complex.I) * a.develop (six true) v i x := by
  simp only [develop,light,turnSeed,twist,mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp [Complex.real_smul] <;> ring

theorem partner_norm (i : SixIndex) :
    productL μ (a.develop (six false) (turnSeed v) i) (a.develop (six false) (turnSeed v) i) =
      productL μ (a.develop (six true) v i) (a.develop (six true) v i) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,a.partner,norm_mul]
  split <;> simp

variable [TopologicalSpace S]
theorem partner_cont (h : Continuous a.light) (c : ∀ i, Continuous (a.develop (six true) v i))
    (i : SixIndex) : Continuous (a.develop (six false) (turnSeed v) i) := by
  have p : Continuous (fun b : Bool => if b then Complex.I else -Complex.I) :=
    continuous_of_discreteTopology
  simp_rw [show a.develop (six false) (turnSeed v) i =
    fun x => (if a.light x then Complex.I else -Complex.I) * a.develop (six true) v i x from funext (a.partner v i)]
  exact (p.comp h).mul (c i)

theorem orientation_read (d : Trivialization μ) (h : d.orientation = a.light) (x : S) (z w : ℂ) :
    d.read x z ((if a.light (d.pt x z) then Complex.I else -Complex.I)*w) =
      conj (if a.light x then Complex.I else -Complex.I) * d.read x z w := by
  rw [Trivialization.read,Trivialization.read,h]
  cases a.light x <;> cases a.light (d.pt x z) <;> simp

def partner_generators (d : Trivialization μ) (h : d.orientation = a.light)
    (r : Generators d (a.develop (six true) v)) :
    Generators d (a.develop (six false) (turnSeed v)) where
  q i x z := conj (if a.light x then Complex.I else -Complex.I) * r.q i x z
  holo i x := (r.holo i x).const_mul _
  change i x z hz := by
    rw [a.partner,a.orientation_read d h,r.change _ _ _ hz,mul_left_comm]

#print axioms partner_norm
#print axioms partner_generators
end
end Klein.Stability.Tiles.Triangulation
