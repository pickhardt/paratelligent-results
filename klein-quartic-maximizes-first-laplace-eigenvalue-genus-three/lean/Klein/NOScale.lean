import NOPositive
/-! Normalize from one nonzero seed value. The disk estimate converts
zero area mass to pointwise vanishing, even on tile boundaries. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset MeasureTheory ComplexTest Symmetry
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} (a : Triangulation H μ ν g) {s : Bool}

attribute [local instance] Atlas.Chamber.measurable Atlas.Chamber.finite

variable (r : Six actual s) (v : SixIndex → a.chamber.T → ℂ)

def coefficient := (Real.sqrt (56 * a.seedMass v))⁻¹

def normalizeSeed (i : SixIndex) (x : a.chamber.T) := a.coefficient v • v i x

theorem normalized (i : SixIndex) (x : S) :
    a.develop r (a.normalizeSeed v) i x = a.coefficient v • a.develop r v i x := by
  simp only [develop,normalizeSeed,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _


variable [TopologicalSpace S] [CompactSpace S] [BorelSpace S]
    (cv : ∀ i, Continuous (a.develop r v i)) {d : Trivialization μ}
    (q : Generators d (a.develop r v))

omit [CompactSpace S] [BorelSpace S] in
include cv in
theorem normalize_cont (i : SixIndex) : Continuous (a.develop r (a.normalizeSeed v) i) := by
  rw [show a.develop r (a.normalizeSeed v) i =
    fun x => a.coefficient v • a.develop r v i x from funext (a.normalized r v i)]
  exact continuous_const.smul (cv _)

def normalize_generators (q : Generators d (a.develop r v)) :
    Generators d (a.develop r (a.normalizeSeed v)) where
  q i x z := a.coefficient v • q.q i x z
  holo i x := (q.holo i x).const_smul _
  change i x z h := by
    rw [a.normalized,mul_smul_comm,← q.change i x z h]
    unfold Trivialization.read
    split <;> simp [Complex.real_smul]

include cv q in
theorem normalize_unit (n : ∃ i x, v i x ≠ 0) (i : SixIndex) :
    productL μ (a.develop r (a.normalizeSeed v) i) (a.develop r (a.normalizeSeed v) i) = 1 := by
  have pos := mul_pos (by norm_num : (0:ℝ) < 56) (a.seed_positive r v cv q n)
  rw [a.seed_norm _ _ (a.normalize_cont r v cv)]
  simp only [normalizeSeed,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.mul_sum,integral_const_mul]
  change 56*(a.coefficient v^2*a.seedMass v) = 1
  rw [coefficient,inv_pow,Real.sq_sqrt pos.le,mul_left_comm,inv_mul_cancel₀ pos.ne']

#print axioms normalize_unit
#print axioms normalize_generators
end
end Klein.Stability.Tiles.Triangulation
