import HFOrbit
import HJTensor

/-! # The orientation-preserving character on the tangent six

On the subgroup of order 168 the two real forms of the tangent
representation agree. Their character takes values 6, 2, 0, -1
with multiplicities 1, 21, 98, 48. Contracting the second moment
against the identity gives Schur orthogonality without any group
averaging estimate as an assumption.
-/
namespace Klein.Core
open Finset MeasureTheory Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Stability.Symmetry
open scoped ComplexConjugate
namespace Rotation
abbrev V := Fin 6
abbrev G := Fin 168

structure Action (t : ℝ) where
  R : G → Square V
  counts : ∀ g, ∀ f : ℝ → ℝ,
    ∑ h, f (dot (R g) (R h)) = f 6 + 21*f 2 + 98*f 0 + 48*f (-1)
  norm : ∀ g, dot (R g) (R g) = 6
  seed : SixVector
  unitary : ∀ g, sqSize (fun j => ∑ i, seed i * (R g (i,j):ℂ)) = t^2

namespace Action
variable {t : ℝ} (a : Action t)
def moment : Square (V × V) := ∑ g, tensor (a.R g) (a.R g)
def law : Square (V × V) := fun ij =>
  28 * delta ij.1.1 ij.2.1 * delta ij.1.2 ij.2.2

theorem law_norm : dot law law = 168^2 := by
  simp [dot,law,delta,Fintype.sum_prod_type,V]
  norm_num

theorem law_component (g : G) : dot (tensor (a.R g) (a.R g)) law = 168 := by
  have h : dot (tensor (a.R g) (a.R g)) law = 28 * dot (a.R g) (a.R g) := by
    unfold dot
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro ik _
    rw [Fintype.sum_prod_type]
    simp [tensor,law,delta]
    ring
  rw [h,a.norm]
  norm_num

theorem law_match : dot a.moment law = 168^2 := by
  rw [moment,dot_sum]
  simp only [law_component]
  norm_num [G]

theorem moment_norm : dot a.moment a.moment = 168^2 := by
  unfold moment
  rw [square_sum]
  simp only [dot_tensor]
  have m (g : G) := a.counts g (fun x => x*x)
  simp only [m]
  norm_num [G]

theorem same (i j k l : V) :
    ∑ g, a.R g (i,k) * a.R g (j,l) = 28 * delta i j * delta k l := by
  have z := dot_eq (a.moment_norm.trans a.law_match.symm)
    (law_norm.trans a.law_match.symm) ((i,k),(j,l))
  simpa only [moment,law,sum_apply,tensor] using z

def vector (g : G) : SixVector := fun j => ∑ i, a.seed i * (a.R g (i,j):ℂ)

theorem covariance (j k : V) :
    ∑ g, a.vector g j * conj (a.vector g k) =
      if j = k then ((28 * sqSize a.seed : ℝ):ℂ) else 0 := by
  have term (g : G) : a.vector g j * conj (a.vector g k) =
      ∑ i, ∑ l, (a.seed i * conj (a.seed l)) * ((a.R g (i,j) * a.R g (l,k):ℝ):ℂ) := by
    rw [vector,vector,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [term]
  rw [sum_comm]
  have diag (i : V) : (∑ g, ∑ l, (a.seed i * conj (a.seed l)) *
      ((a.R g (i,j) * a.R g (l,k):ℝ):ℂ)) =
      if j = k then ((28 * ‖a.seed i‖^2:ℝ):ℂ) else 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum,← Complex.ofReal_sum,a.same]
    by_cases e : j = k
    · rw [Finset.sum_eq_single i]
      · simp [e,delta,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]
      · intro l _ ne
        simp [delta,Ne.symm ne]
      · simp
    · simp [e,delta]
  simp_rw [diag]
  by_cases e : j = k
  · simp [e,sqSize,Complex.ofReal_sum,mul_sum]
  · simp [e]

def orbit : Orbit t where
  col := a.vector
  unitary := a.unitary
  scalar := ⟨28 * sqSize a.seed,a.covariance⟩

#print axioms orbit
end Action
end Rotation
end
end Klein.Core
