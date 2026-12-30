import NineteenSurface
import NineteenProject
import NineteenJetPower

/-! # Pointwise representatives of the bottom eigenspaces

A vector supported on a finite eigenvalue block is equal in L² to
its finite spectral projection. We lift this finite sum to functions,
using linearity of the chart Laplacian. No termwise differentiation
of an infinite expansion is needed. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Lens
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}

private def Mode (p : X → ℂ → X) (a : ℝ) (F : Lp ℝ 2 μ) : Prop :=
  ∃ φ : X → ℝ, (F : X → ℝ) =ᵐ[μ] φ ∧ C2 p φ ∧ ∀ x, lap p φ x = a * φ x

namespace Mode
variable {a : ℝ} {F G : Lp ℝ 2 μ}

private theorem constant (b : ℝ) (e : (F : X → ℝ) =ᵐ[μ] fun _ => b) (k : a*b = 0) :
    Mode p a F := by
  refine ⟨fun _ => b,e,fun _ => contDiffAt_const,fun _ => ?_⟩
  change (chartJet (fun _ => b)).l = a * b
  rw [(AtJet.constant b).2,k]

private theorem add (h : Mode p a F) (k : Mode p a G) : Mode p a (F+G) := by
  obtain ⟨f,ef,df,lf⟩ := h
  obtain ⟨g,eg,dg,lg⟩ := k
  refine ⟨fun x => f x + g x,?_,fun x => (df x).add (dg x),fun x => ?_⟩
  · filter_upwards [Lp.coeFn_add F G,ef,eg] with x e u v
    rw [e,Pi.add_apply,u,v]
  · change (chartJet (fun z => chart p f x z + chart p g x z)).l = _
    rw [chartJet_add (df x) (dg x)]
    change lap p f x + lap p g x = a * (f x + g x)
    rw [lf,lg,mul_add]

private theorem scale (h : Mode p a F) (r : ℝ) : Mode p a (r • F) := by
  obtain ⟨f,ef,df,lf⟩ := h
  refine ⟨fun x => r * f x,?_,fun x => contDiffAt_const.mul (df x),fun x => ?_⟩
  · filter_upwards [Lp.coeFn_smul r F,ef] with x e u
    rw [e,Pi.smul_apply,smul_eq_mul,u]
  · change (chartJet (fun z => r * chart p f x z)).l = _
    rw [chartJet_mul contDiffAt_const (df x),(AtJet.constant r).2]
    simp only [Jet.mul,inner_zero_left,mul_zero,zero_mul,add_zero,sub_zero]
    change r * lap p f x = a * (r * f x)
    rw [lf,mul_left_comm]

private theorem sum (S : Finset ℕ) (v : ℕ → Lp ℝ 2 μ)
    (h : ∀ i ∈ S, Mode p a (v i)) : Mode p a (∑ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact constant 0 (Lp.coeFn_zero ℝ 2 μ) (mul_zero a)
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Mode

namespace Resolution
variable [TopologicalSpace X] (s : Resolution μ p)

private theorem basis_mode (i : ℕ) : Mode p (withZero s.lam i) (s.b.fn i) := by
  cases i with
  | zero => exact Mode.constant _ s.constant (zero_mul _)
  | succ k => exact ⟨s.φ k,s.version k,s.smooth k,s.eigen k⟩

theorem represent_finite (a : ℝ) (S : Finset ℕ)
    (hs : ∀ i, i ∈ S ↔ withZero s.lam i = a)
    (f : Lp ℝ 2 μ) (h : ∀ i, withZero s.lam i ≠ a → ⟪s.b.fn i,f⟫_ℝ = 0) :
    ∃ φ : X → ℝ, (f : X → ℝ) =ᵐ[μ] φ ∧ C2 p φ ∧ ∀ x, lap p φ x = a * φ x := by
  have fixed : s.b.select S f = f := by
    apply s.b.coeff_ext
    intro i
    simp only [s.b.select_coeff,hs]
    split
    · rfl
    · next e => exact (h i e).symm
  change Mode p a f
  rw [← fixed]
  apply Mode.sum S (fun i => ⟪s.b.fn i,f⟫_ℝ • s.b.fn i)
  intro i hi
  rw [← (hs i).mp hi]
  exact Mode.scale (s.basis_mode i) _

theorem represent (c : Cluster s.lam) (f : Lp ℝ 2 μ)
    (h : ∀ i, withZero s.lam i ≠ s.lam 0 → ⟪s.b.fn i,f⟫_ℝ = 0) :
    ∃ φ : X → ℝ, (f : X → ℝ) =ᵐ[μ] φ ∧ C2 p φ ∧ ∀ x, lap p φ x = s.lam 0 * φ x :=
  s.represent_finite _ _ c.mem_firstSet f h

theorem represent_second (c : Cluster s.lam) (f : Lp ℝ 2 μ)
    (h : ∀ i, withZero s.lam i ≠ s.lam 3 → ⟪s.b.fn i,f⟫_ℝ = 0) :
    ∃ φ : X → ℝ, (f : X → ℝ) =ᵐ[μ] φ ∧ C2 p φ ∧ ∀ x, lap p φ x = s.lam 3 * φ x :=
  s.represent_finite _ _ c.mem_secondSet f h

#print axioms represent
#print axioms represent_second
end Resolution
end
end Bolza.Quasi.Surface
