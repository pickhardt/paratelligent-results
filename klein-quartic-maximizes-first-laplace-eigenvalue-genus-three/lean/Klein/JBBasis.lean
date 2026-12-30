import HBSpectral
/-! # The graph domain of the reference Laplacian

The spectral theorem supplies Parseval and the description of the
domain in an orthonormal eigenbasis. The next spectral window and the
identified first eigenvalue are external data. All three multipliers
for the zero, first and remaining spectrum are constructed below. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles

structure Expansion (c : Calculus H) (g : ℝ) where
  eigen : ℕ → ℝ
  coeff : H →ₗ[ℝ] (ℕ → ℝ)
  parseval : ∀ f h, HasSum (fun i => coeff f i * coeff h i) ⟪f,h⟫
  faithful : Function.Injective c.u
  domain : ∀ a : ℕ → ℝ, Summable (fun i => (a i)^2) →
    Summable (fun i => (eigen i * a i)^2) → ∃ x, c.global x ∧ ∀ i, coeff (c.u x) i = a i
  diagonal : ∀ x, c.global x → ∀ i, coeff (c.lap x) i = eigen i * coeff (c.u x) i
  first : 2.575 < g ∧ g < 2.71
  levels : ∀ i, eigen i = 0 ∨ eigen i = g ∨ 5.5 ≤ eigen i

namespace Expansion
variable {c : Calculus H} {g : ℝ} (b : Expansion c g)

theorem full (x : H) : HasSum (fun i => (b.coeff x i)^2) (‖x‖^2) := by
  simpa only [sq,real_inner_self_eq_norm_sq] using b.parseval x x

theorem ext {x y : H} (h : ∀ i, b.coeff x i = b.coeff y i) : x = y := by
  have e := b.full (x-y)
  simp only [map_sub,Pi.sub_apply,h,sub_self,zero_pow (by decide : 2 ≠ 0)] at e
  have z : ‖x-y‖^2 = 0 := e.unique hasSum_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))

theorem square {m : ℕ → ℝ} (hm : ∀ i, |m i| ≤ 3) (x : H) :
    Summable (fun i => (m i * b.coeff x i)^2) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ ((b.full x).summable.mul_left 9)
  intro i
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_abs (m i),hm i,abs_nonneg (m i)])
    (sq_nonneg _)

structure Symbol where
  m : ℕ → ℝ
  val : ∀ i, |m i| ≤ 3
  lap : ∀ i, |b.eigen i * m i| ≤ 3

variable (a : b.Symbol)

theorem lift (x : H) :
    ∃ w, c.global w ∧ ∀ i, b.coeff (c.u w) i = a.m i * b.coeff x i := by
  apply b.domain _ (b.square a.val _)
  simpa only [mul_assoc] using b.square a.lap x

def realize (x : H) := (b.lift a x).choose

theorem realize_spec (x : H) (i : ℕ) :
    b.coeff (c.u (b.realize a x)) i = a.m i * b.coeff x i := (b.lift a x).choose_spec.2 i

def op : H →ₗ[ℝ] H where
  toFun := b.realize a
  map_add' x y := by
    apply b.faithful
    apply b.ext
    intro i
    rw [map_add c.u,map_add b.coeff,Pi.add_apply,b.realize_spec,b.realize_spec,
      b.realize_spec,map_add b.coeff,Pi.add_apply,mul_add]
  map_smul' k x := by
    apply b.faithful
    apply b.ext
    intro i
    simp only [RingHom.id_apply,map_smul,Pi.smul_apply,smul_eq_mul,b.realize_spec]
    ring

theorem regular (x : H) : c.global (b.op a x) := (b.lift a x).choose_spec.1

theorem action (x : H) (i : ℕ) : b.coeff (c.u (b.op a x)) i = a.m i * b.coeff x i :=
  (b.lift a x).choose_spec.2 i

theorem adjoint (x y : H) : ⟪c.u (b.op a x),y⟫ = ⟪x,c.u (b.op a y)⟫ := by
  apply (b.parseval _ y).unique
  refine (b.parseval x (c.u (b.op a y))).congr_fun ?_
  intro i
  rw [b.action,b.action]
  ring

#print axioms adjoint
end Expansion
end Tiles
end
end Klein.Stability
