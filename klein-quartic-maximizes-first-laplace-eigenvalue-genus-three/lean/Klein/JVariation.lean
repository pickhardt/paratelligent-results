import JLocal

/-! # The twelve tangent entries suffice

Fix both bases at the reference metric. In each six-dimensional
summand the only data needed are the Wirtinger integrals on its
six generators. The two sums use real coefficients. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S B : Type} [TopologicalSpace S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
  {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure B} [IsFiniteMeasure ν]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {g t eig : ℝ}

open ComplexColumn
abbrev SixIndex := Fin 6

def wirtinger (m a b c d : ℂ) : ℂ :=
  -(conj m * ((a+Complex.I*b)*conj (c-Complex.I*d)) +
      m * ((a-Complex.I*b)*conj (c+Complex.I*d)))

theorem polar_eq (m a b c d : ℂ) : polar m a b c d = wirtinger m a b c d := by
  apply Complex.ext <;> simp [polar,wirtinger] <;> ring

def linearEntry (a b c d : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun m := polar m a b c d
  map_add' := by intros; simp [polar]; ring
  map_smul' := by intros; simp [polar,Complex.real_smul]; ring

def synth (v : SixIndex → S → ℂ) (z : SixIndex → ℝ) (x : S) :=
  ∑ k, z k • v k x

variable {p : Physical μ ν c g} (F : Fields p)

def refEntry (x : S) (i j : I) := linearEntry
  (F.e.dx F.Y x i) (F.e.dy F.Y x i) (F.e.dx F.Y x j) (F.e.dy F.Y x j)

structure SixFields (A : SixIndex → Column.CMat) where
  v : SixIndex → S → ℂ
  continuous : ∀ k, Continuous (v k)
  entry : ∀ k, ∀ i j : I, A k i.val j.val = ∫ x, wirtinger (v k x)
    (F.e.dx F.Y x i) (F.e.dy F.Y x i) (F.e.dx F.Y x j) (F.e.dy F.Y x j) ∂μ

variable {F} {A : SixIndex → Column.CMat} (R : SixFields F A)
  (dx : Continuous (F.e.dx F.Y)) (dy : Continuous (F.e.dy F.Y))
include dx dy

theorem SixFields.integrable (k : SixIndex) (i j : I) :
    Integrable (fun x => refEntry F x i j (R.v k x)) μ := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  change Continuous (fun x => polar (R.v k x) (F.e.dx F.Y x i) (F.e.dy F.Y x i)
      (F.e.dx F.Y x j) (F.e.dy F.Y x j))
  have h := R.continuous k
  have d₁ : Continuous (fun x => conj (F.e.dx F.Y x j)) := Complex.continuous_conj.comp (by fun_prop : Continuous (fun x => F.e.dx F.Y x j))
  have d₂ : Continuous (fun x => conj (F.e.dy F.Y x j)) := Complex.continuous_conj.comp (by fun_prop : Continuous (fun x => F.e.dy F.Y x j))
  unfold polar
  fun_prop

theorem SixFields.mix_eq (z : SixIndex → ℝ) (i j : I) :
    Integrable (fun x => refEntry F x i j (synth R.v z x)) μ ∧
    mix A z i.val j.val = ∫ x, refEntry F x i j (synth R.v z x) ∂μ := by
  have w (k : SixIndex) (_ : k ∈ univ) :
      Integrable (fun x => z k • refEntry F x i j (R.v k x)) μ :=
    (R.integrable dx dy k i j).smul (z k)
  simp only [synth,map_sum,map_smul]
  refine ⟨integrable_finset_sum _ w,?_⟩
  rw [mix_eval,integral_finset_sum _ w]
  apply sum_congr rfl
  intro k _
  rw [R.entry,integral_smul,Complex.real_smul]
  simp only [refEntry,linearEntry,LinearMap.coe_mk,AddHom.coe_mk,polar_eq]

#print axioms SixFields.mix_eq

end
end Klein.Stability.ComplexTest
