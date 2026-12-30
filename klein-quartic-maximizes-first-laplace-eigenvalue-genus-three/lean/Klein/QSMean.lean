import QSAction
import QGMove

/-! An invariant Hermitian matrix for the preserving subgroup. -/
namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

open ComplexColumn (item)
open Projective (named relative times_relative)
open Tiles.Triangulation (times_sign labelled_element)

def diag3 (d : Fin 3 → ℂ) : M := fun i j => if i = j then d i else 0
def seventh (z : ℂ) : M := diag3 ![z,z^4,z^2]
def cycle : M := fun i j => if j = i+1 then 1 else 0

structure MarkedAction where
  A : Column.G → M
  identity : A E0 = one
  action : ∀ u ∈ group, ∀ v ∈ group, u.sign = true → v.sign = true →
    A (u.times v) = mult (A u) (A v)
  diagonal : ∃ u ∈ group, u.sign = true ∧ ∃ z : ℂ, z^7 = 1 ∧ z ≠ 1 ∧ A u = seventh z
  cyclic : ∃ u ∈ group, u.sign = true ∧ A u = cycle

theorem dagger_mult (A B : M) : dagger (mult A B) = mult (dagger B) (dagger A) := by
  funext i j
  simp only [dagger,mult,map_sum,map_mul]
  exact sum_congr rfl fun k _ => mul_comm _ _

def liftM (A B : M) := mult (mult A B) (dagger A)
theorem lift_mul (A B : M) : liftM A (mult B (dagger B)) =
    mult (mult A B) (dagger (mult A B)) := by
  rw [liftM,dagger_mult,assoc_mult,assoc_mult]

theorem lift_sum (A : M) (B : G → M) (i j : Fin 3) :
    liftM A (fun a b => ∑ k, B k a b) i j = ∑ k, liftM A (B k) i j := by
  simp only [liftM,mult,Fin.sum_univ_three]
  simp only [sum_add_distrib,← sum_mul,← mul_sum]

namespace MarkedAction
variable (a : MarkedAction)

def term (k : G) : M :=
  if (item k).sign then mult (a.A (item k)) (dagger (a.A (item k))) else fun _ _ => 0
def mean : M := fun i j => ∑ k, a.term k i j

theorem translated (k : G) (s : (item k).sign = true) (h : G) :
    liftM (a.A (item k)) (a.term h) = a.term ((relative k).symm h) := by
  have p : (item k).times (item h) = item ((relative k).symm h) := by
    simpa using times_relative k ((relative k).symm h)
  unfold term
  rw [← p,times_sign,s,if_pos rfl]
  split
  next t =>
    rw [a.action _ (named k) _ (named h) s t,lift_mul]
  next =>
    funext i j
    simp [liftM,mult]

theorem invariant {u : Column.G} (hu : u ∈ group) (s : u.sign = true) :
    liftM (a.A u) a.mean = a.mean := by
  obtain ⟨k,rfl⟩ := labelled_element hu
  funext i j
  unfold mean
  rw [lift_sum]
  simp_rw [a.translated k s]
  exact Equiv.sum_comp (relative k).symm (fun h => a.term h i j)

theorem diagonal_positive (i : Fin 3) : 0 < (a.mean i i).re := by
  rw [mean,Complex.re_sum]
  apply sum_pos'
  · intro k _
    unfold term
    split
    · simp only [mult,dagger,Complex.re_sum]
      apply sum_nonneg
      intro j _
      simp [Complex.mul_re]
      nlinarith [sq_nonneg (a.A (item k) i j).re,sq_nonneg (a.A (item k) i j).im]
    · simp
  · have h : item 0 = E0 := by rw [Projective.enumeration];rfl
    refine ⟨0,mem_univ _,?_⟩
    have s : E0.sign = true := by decide
    simp [term,h,s,a.identity,mult,dagger,one]

#print axioms invariant
end MarkedAction
end
end Klein.Stability.Symmetry.Canonical
