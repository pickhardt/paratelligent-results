import VWindow
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-! The scalar spectrum repeated in the sixteen real directions of the
complex column. Nonnegativity permits flattening the sum of squared
coefficients. Polarization then gives the mixed Parseval identity. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure VectorBasis (c : Calculus H) (g : ℝ) where
  scalar : ScalarSpectrum g
  coeff : H →ₗ[ℝ] (ℕ → Fin 16 → ℝ)
  parseval : ∀ f, HasSum (fun n => ∑ j, (coeff f n j)^2) (‖f‖^2)
  faithful : Function.Injective c.u
  domain : ∀ a : ℕ → Fin 16 → ℝ, Summable (fun n => ∑ j, (a n j)^2) →
    Summable (fun n => ∑ j, (scalar.eigen n * a n j)^2) →
    ∃ x, c.global x ∧ ∀ n j, coeff (c.u x) n j = a n j
  diagonal : ∀ x, c.global x → ∀ n j,
    coeff (c.lap x) n j = scalar.eigen n * coeff (c.u x) n j

namespace VectorBasis
variable {c : Calculus H} {g : ℝ} (b : VectorBasis c g)

def e : ℕ ≃ ℕ × Fin 16 := Nat.divModEquiv 16

private theorem blocks (a : ℕ → Fin 16 → ℝ) :
    Summable (fun i : ℕ × Fin 16 => (a i.1 i.2)^2) ↔
      Summable (fun n => ∑ j, (a n j)^2) := by
  rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
  simp only [tsum_fintype]
  exact ⟨And.right,fun h => ⟨fun _ => (hasSum_fintype _).summable,h⟩⟩

def flat : H →ₗ[ℝ] (ℕ → ℝ) where
  toFun f i := b.coeff f (e i).1 (e i).2
  map_add' f h := by ext; simp
  map_smul' k f := by ext; simp

theorem flat_norm (f : H) : HasSum (fun i => (b.flat f i)^2) (‖f‖^2) := by
  have u := (blocks (b.coeff f)).mpr (b.parseval f).summable
  have s : HasSum (fun n => ∑ j, (b.coeff f n j)^2)
      (∑' i : ℕ × Fin 16, (b.coeff f i.1 i.2)^2) :=
    u.hasSum.prod_fiberwise fun _ => hasSum_fintype _
  rw [← s.unique (b.parseval f)]
  exact e.hasSum_iff.mpr u.hasSum

theorem flat_parseval (f h : H) :
    HasSum (fun i => b.flat f i * b.flat h i) ⟪f,h⟫ := by
  have s := (((b.flat_norm (f+h)).sub (b.flat_norm f)).sub (b.flat_norm h)).mul_left (1/2)
  rw [norm_add_sq_real,show 1/2 * (‖f‖^2 + 2 * ⟪f,h⟫ + ‖h‖^2 - ‖f‖^2 - ‖h‖^2) =
    ⟪f,h⟫ by ring] at s
  apply s.congr_fun
  intro i
  simp only [map_add,Pi.add_apply,Pi.sub_apply]
  ring

def expansion : Expansion c g where
  eigen i := b.scalar.eigen (e i).1
  coeff := b.flat
  parseval := b.flat_parseval
  faithful := b.faithful
  domain a ha hd := by
    let q (n : ℕ) (j : Fin 16) := a (e.symm (n,j))
    have hq : Summable (fun n => ∑ j, (q n j)^2) :=
      (blocks q).mp (e.symm.summable_iff.mpr ha)
    have hq' : Summable (fun n => ∑ j, (b.scalar.eigen n * q n j)^2) := by
      apply (blocks (fun n j => b.scalar.eigen n * q n j)).mp
      simpa only [Function.comp_def,e.apply_symm_apply,q] using e.symm.summable_iff.mpr hd
    obtain ⟨x,hx,hc⟩ := b.domain q hq hq'
    refine ⟨x,hx,fun i => ?_⟩
    change b.coeff (c.u x) (e i).1 (e i).2 = a i
    rw [hc]
    simp [q]
  diagonal x hx i := b.diagonal x hx (e i).1 (e i).2
  first := b.scalar.first
  levels i := b.scalar.levels (e i).1

#print axioms flat_norm
#print axioms flat_parseval
#print axioms expansion
end VectorBasis
end
end Klein.Stability.Tiles.Triangulation.Standard
