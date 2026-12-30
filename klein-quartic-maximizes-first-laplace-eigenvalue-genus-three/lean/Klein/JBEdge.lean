import JBBanks
/-! # Edge discrepancies and the choice of a common bound

The directed derivative has the opposite reflection sign to the
value. On a circular edge the transported coordinate order is that
of the reflected side. Radial edges have matching traces. The same
side coordinate y is shared by the two tests. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open Column
variable {B : Type} [MeasurableSpace B] {ν : Measure B}

def discontinuity (c : Calculus H) (f : H) (b : Bool) : H :=
  if b then c.normal f else c.jump f

structure Edges (ν : Measure B) (c : Calculus H) (f : H) where
  circle : B → Bool
  y : B → ℝ
  bounds : ∀ x, |y x| ≤ 1
  metric : B → ℝ
  disk : ∀ x, |metric x| ≤ 1
  L : Bool → B → ℕ → ℂ
  R : Bool → B → ℕ → ℂ
  radial : ∀ b x, circle x = false → ∀ i ∈ range 8, L b x i = R b x i
  left : ∀ b x, circle x = true → ∀ i ∈ range 8,
    L b x i = (Trial.trace 2 ((side 2).perm i).1 b).field b (y x)
  right : ∀ b x, circle x = true → ∀ i ∈ range 8,
    R b x i = -(Trial.signedPhase b ((side 2).perm i).2) * (Trial.trace 2 i b).field b (y x)
  int : ∀ b, Integrable (fun x => (if b then metric x else 1)^2 *
    ∑ i ∈ range 8, ‖L b x i - R b x i‖^2) ν
  realization : ∀ b, ‖discontinuity c f b‖^2 = ∫ x, (if b then metric x else 1)^2 *
    (∑ i ∈ range 8, ‖L b x i - R b x i‖^2) ∂ν

namespace Edges
variable {c : Calculus H} {f : H} (e : Edges ν c f)
def size (b : Bool) (x : B) := (if b then e.metric x else 1)^2 *
    ∑ i ∈ range 8, ‖e.L b x i - e.R b x i‖^2

theorem bound (b : Bool) (x : B) :
    e.size b x ≤ ∑ i ∈ range 8, ‖(Trial.jumpFields b i).value b (e.y x)‖^2 := by
  have s : (if b then e.metric x else 1)^2 ≤ 1 := by
    split
    · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (e.disk x) 2
    · norm_num
  refine (mul_le_of_le_one_left (sum_nonneg (fun i _ => sq_nonneg _)) s).trans ?_
  apply sum_le_sum
  intro i hi
  cases h : e.circle x
  · rw [e.radial b x h i hi,sub_self,norm_zero]; exact le_trans (by norm_num) (sq_nonneg _)
  · rw [e.left b x h i hi,e.right b x h i hi,neg_mul,sub_neg_eq_add]
    exact le_rfl

def largest (c : Calculus H) (f : H) : Bool := decide (‖c.jump f‖ ≤ ‖c.normal f‖)
def J (c : Calculus H) (f : H) := ‖discontinuity c f (largest c f)‖

theorem jumps (c : Calculus H) (f : H) :
    ‖c.normal f‖ ≤ J c f ∧ ‖c.jump f‖ ≤ J c f := by
  unfold J largest discontinuity
  by_cases h : ‖c.jump f‖ ≤ ‖c.normal f‖
  · simp [h]
  · simp [h,(not_le.mp h).le]

#print axioms bound
end Edges
end Tiles
end
end Klein.Stability
