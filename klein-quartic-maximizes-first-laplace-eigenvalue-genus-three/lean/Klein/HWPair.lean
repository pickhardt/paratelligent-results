import HWCollar
import HWSchur

/-! # Twenty-one core variations from the twist-length law

Coordinates are orthonormal and adapted to the two real tangent
representations. Quarter-turn interchanges them. The signs of twists
and of the cosine matrix enter through one global sign. No rank,
preimage vectors, spectral estimates or scalar block identities are
needed from the geometric data. -/
namespace Klein.Core
open Finset Klein.Stability.Symmetry WolpertData
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def entriesP (Z : ℕ → Space) (j : V) : Vec I := fun i => left (Z i.val) j
def entriesQ (Z : ℕ → Space) (j : V) : Vec I := fun i => right (Z i.val) j

open Real in
def triangleAngle (L : ℝ) := 2*cos (π/7)^2 / cosh (L/16)^2 - 1

open Real in
theorem angle {L : ℝ} {z : Box.Point} (r : Box.Reference L z) : triangleAngle L = angleCos := by
  have e : 2*cos (π/7)^2 = cosh (L/8) + 1/2 := by
    rw [r.polygon,show 2*π/7=2*(π/7) by ring,cos_two_mul]
    ring
  have h : 2*cosh (L/16)^2 = cosh (L/8)+1 := by
    have k := cosh_two_mul (L/16)
    rw [show 2*(L/16)=L/8 by ring] at k
    linarith only [k,cosh_sq_sub_sinh_sq (L/16)]
  have l : 0 < cosh (L/8)+1 := by linarith only [cosh_pos (L/8)]
  have a : angleCos = cosh (L/8)/(cosh (L/8)+1) := by
    rw [angleCos,r.polygon,show 1/2+cos (2*π/7)+1=3/2+cos (2*π/7) by ring]
  rw [a,triangleAngle,e,show cosh (L/16)^2 = (cosh (L/8)+1)/2 by linarith only [h]]
  field_simp
  ring

structure Wolpert (t : ℝ) (y : ℕ → ℝ) where
  v : Space
  norm : dot v v = t^2
  grad : ℕ → Space
  variation : ∀ i ∈ range 21, y i = dot (grad i) v
  L : ℝ
  z : Box.Point
  regular : Box.Reference L z
  modes : ∀ i ∈ range 21, Gradient (dot (grad i) (grad i)) L
  sign : ℝ
  orientation : sign = 1 ∨ sign = -1
  crossings : ∀ i ∈ range 21, ∀ j ∈ range 21,
    dot (grad i) (turn (grad j)) = (sign*2*triangleAngle L)*(Darts.cosineEntry i j:ℝ)
  translate : Group → Equiv.Perm Group
  identity : ∀ g, translate g g = 0
  plus : Six (Projective.table translate identity) true
  minus : Six (Projective.table translate identity) false
  act : Act
  equivP : ∀ g i j, combo (plus.R g i) (entriesP grad) j = entriesP grad i (act g j)
  equivQ : ∀ g i j, combo (minus.R g i) (entriesQ grad) j = entriesQ grad i (act g j)

namespace Wolpert
variable {t : ℝ} {y : ℕ → ℝ} (a : Wolpert t y)

theorem collar (i : ℕ) (hi : i ∈ range 21) : dot (a.grad i) (a.grad i) ≤ 2.601 :=
  (a.modes i hi).bound (by linarith only [a.regular.bounds.1]) (by linarith only [a.regular.bounds.2])
    (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem cosine : ∀ i ∈ range 21, ∀ j ∈ range 21,
    dot (a.grad i) (turn (a.grad j)) = (a.sign*2*angleCos)*(Darts.cosineEntry i j:ℝ) := by
  rw [← angle a.regular]
  exact a.crossings

def P : Side a.act a.plus where
  image := entriesP a.grad
  permute := a.equivP

def Q : Side a.act a.minus where
  image := entriesQ a.grad
  permute := a.equivQ

theorem bound : a.P.factor + a.Q.factor ≤ 21*2.601/6 := by
  have z : 6*a.P.factor+6*a.Q.factor ≤ ∑ _ : I, (2.601:ℝ) := by
    rw [a.P.trace,a.Q.trace,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := a.collar _ (mem_range.mpr i.isLt)
    rw [blocks] at h
    exact h
  norm_num at z
  linarith only [z]

theorem energy (x : Space) :
    size (column a.grad x) = dot (left x) (left x) * a.P.factor +
      dot (right x) (right x) * a.Q.factor := by
  let f : Vec I := fun i => column a.grad x i.val
  have e : f = combo (left x) a.P.image + combo (right x) a.Q.image := by
    funext i
    change dot (a.grad i.val) x = _
    rw [dot_symm,blocks]
    rfl
  have h : size (column a.grad x) = dot f f := by
    rw [size,← Fin.sum_univ_eq_sum_range (fun i => (column a.grad x i)^2)]
    simp only [dot,f,sq]
  rw [h,e,Side.norm_add]

theorem schur : size y + size (column a.grad (turn a.v)) ≤ 21*2.601/6*t^2 := by
  have e : size y = size (column a.grad a.v) :=
    sum_congr rfl (fun i hi => congrArg (·^2) (a.variation i hi))
  rw [e,a.energy,a.energy,left_turn,right_turn]
  have m : dot (-right a.v) (-right a.v) = dot (right a.v) (right a.v) := by
    simp [dot]
  have h := mul_le_mul_of_nonneg_right a.bound (sq_nonneg t)
  have n := a.norm
  rw [blocks] at n
  rw [m,← n]
  rw [← n] at h
  linarith only [h]

theorem nonzero : a.sign * 2 * angleCos ≠ 0 := by
  rcases a.orientation with h|h <;> rw [h] <;> linarith only [angleCos_lower]

include a in
theorem exists_pair : Nonempty (Pair t y) := by
  obtain ⟨α,ha,eq⟩ := both a.nonzero a.cosine a.v
  obtain ⟨β,hb,_⟩ := both a.nonzero a.cosine (turn a.v)
  refine ⟨⟨column a.grad (turn a.v),α,β,?_,hb,?_,a.schur⟩⟩
  · exact fun i hi => (a.variation i hi).trans (ha i hi)
  · rw [eq,a.norm]
    rcases a.orientation with h|h <;> rw [h] <;> ring

def pair : Pair t y := Classical.choice a.exists_pair

#print axioms pair
end Wolpert
end
end Klein.Core
