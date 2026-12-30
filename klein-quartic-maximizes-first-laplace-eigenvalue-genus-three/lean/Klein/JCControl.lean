import JCReadout
import JCDrop
import JMPhysical

/-! # Bounds independent of the diagonalizing basis -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
  {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure B} [IsFiniteMeasure ν]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {g t eig : ℝ}

structure Fields (p : Physical μ ν c g) where
  e : Evaluation μ c
  mass : ∀ᵐ x ∂μ, ‖e.val p.model.f x‖^2 = KDensity.value (p.model.surface.coord x)
  energy : ∀ᵐ x ∂μ, ‖e.dx p.model.f x‖^2 + ‖e.dy p.model.f x‖^2 =
    KDensity.energy (p.model.surface.coord x)

structure Deformation (p : Physical μ ν c g) (F : Fields p) (t eig : ℝ) where
  frame : CoFrame μ t eig
  green : F.e.Green frame p.model.s
  v : H
  tangent : v ∈ p.calibration.symmetry.tangent
  size : ‖v‖ = t
  variation : (green.tensor p.model.f).Rows (p.calibration.symmetry.L v)

namespace Fields
variable {p : Physical μ ν c g} (F : Fields p)

abbrev Y (_F : Fields p) := p.model.s.Y p.model.f
def a (b : Basis) (i : ℕ) := F.e.realF F.Y (b (slot i))
def d (b : Basis) (i : ℕ) := F.e.imagF F.Y (b (slot i))
def r (b : Basis) (i : ℕ) := F.e.grad F.Y (b (slot i))
def s (b : Basis) (i : ℕ) := F.e.igrad F.Y (b (slot i))

variable {F} (D : Deformation p F t eig) (lo : 0 < t) (hi : t ≤ 0.065) (b : Basis)
include lo hi D

theorem rows (i : ℕ) :
    Row μ g eig D.frame.m (fun x => Real.exp (D.frame.metric.u x)^2) (F.a b i) (F.r b i) ∧
    Row μ g eig D.frame.m (fun x => Real.exp (D.frame.metric.u x)^2) (F.d b i) (F.s b i) :=
  D.green.rows _ (by linarith only [p.center.tight.1]) lo.le hi _

theorem mass_sum : (∑ i ∈ range 8, both μ D.frame.m (F.a b) (F.d b) i) ≤ 58*t^2 := by
  let f := p.model.f
  let y := F.Y
  let E := f-y
  have e := F.e.volume E
  let l := p.center.col.column.localColumn
  refine account (B:=57.5) (D.frame.weight lo.le) _ _ (fun x => ‖F.e.val f x‖^2)
    (fun x => ‖F.e.val y x‖^2) (fun x => ‖F.e.val E x‖^2)
    (fun i _ => (rows D lo hi b i).1.massInt)
    (fun i _ => (rows D lo hi b i).2.massInt)
    (fun x => components b (F.e.val y x))
    (F.mass.mono (fun _ h => h.le.trans (KDensity.valueBounds _).2))
    (fun _ => sq_nonneg _) ?_ e.1 ?_ (by norm_num)
  · intro x
    dsimp only [E]
    rw [map_sub,Pi.sub_apply]
    exact young _ _
  · rw [e.2]
    exact pow_le_pow_left₀ l.E.u0 (by linarith only [l.volumeError]) 2

theorem grad_sum : (∑ i ∈ range 8, both μ D.frame.m (F.r b) (F.s b) i) ≤ 185*t^2 := by
  let f := p.model.f
  let y := F.Y
  let E := f-y
  have e := F.e.energy E
  let l := p.center.col.column.localColumn
  let A := fun w x => ‖F.e.dx w x‖^2 + ‖F.e.dy w x‖^2
  refine account (B:=184) (D.frame.weight lo.le) _ _ (A f) (A y) (A E)
    (fun i _ => (rows D lo hi b i).1.gradInt)
    (fun i _ => (rows D lo hi b i).2.gradInt)
    (fun x => gradients b (F.e.dx y x) (F.e.dy y x))
    (F.energy.mono (fun _ h => h.le.trans (KDensity.energyBounds _).2))
    (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ e.1 ?_ (by norm_num)
  · intro x
    dsimp only [A,E]
    rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply]
    linarith only [young (F.e.dx f x) (F.e.dx y x),young (F.e.dy f x) (F.e.dy y x)]
  · dsimp only [A]
    rw [e.2]
    exact pow_le_pow_left₀ l.E.v0 l.gradientError 2

theorem projected : (∑ i ∈ range 8, joint μ (F.a b) (F.d b) i) =
    p.center.col.column.localColumn.Y.u^2 := by
  let T := fun i x => (F.a b i x)^2+(F.d b i x)^2
  have u (i : ℕ) (h : i ∈ range 8) : Integrable (T i) μ :=
    (rows D lo hi b i).1.sq.add (rows D lo hi b i).2.sq
  have eq : ∑ i ∈ range 8, joint μ (F.a b) (F.d b) i =
      ∑ i ∈ range 8, ∫ x, T i x ∂μ :=
    sum_congr rfl fun i _ => (integral_add (rows D lo hi b i).1.sq (rows D lo hi b i).2.sq).symm
  rw [eq,← integral_finset_sum _ u]
  refine Eq.trans ?_ (F.e.volume F.Y).2
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simpa only [Real.norm_eq_abs,sq_abs] using components b (F.e.val F.Y x)

#print axioms projected
end Fields
end
end Klein.Stability.ComplexTest
