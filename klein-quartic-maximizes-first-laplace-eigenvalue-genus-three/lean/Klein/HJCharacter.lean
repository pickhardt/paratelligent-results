import HJTensor
/-! # The real six-dimensional characters of PGL(2,7)

Only relative products g⁻¹h occur. Each row of the relative class
table contains the nine conjugacy classes with the indicated sizes.
The two tangent representations agree through order seven and have
opposite signs on the order-eight classes. -/
namespace Klein.Stability.Symmetry
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

abbrev G := Fin 336
abbrev V := Fin 6
abbrev E := Fin 8

def weight (s : Bool) (i : Fin 9) : ℝ :=
  if i=0 then 6 else if i=1 then 2 else if i=6 then -1 else
    if i=7 then (if s then √2 else -√2) else
    if i=8 then (if s then -√2 else √2) else 0

structure Table where
  relative : G → G → G
  cls : G → Fin 9
  identity : ∀ g, cls (relative g g) = 0
  counts : ∀ g (f : Fin 9 → ℝ),
    (∑ h, f (cls (relative g h))) =
      f 0 + 21*f 1 + 28*f 2 + 56*f 3 + 42*f 4 + 56*f 5 + 48*f 6 + 42*f 7 + 42*f 8

structure Six (T : Table) (s : Bool) where
  R : G → V → Vec V
  orthogonal : ∀ g h i j, dot (R g i) (R h j) = R (T.relative g h) j i
  character : ∀ g, ∑ i, R g i i = weight s (T.cls g)

namespace Table
variable (T : Table)

theorem zero (s : Bool) (g : G) : (∑ h, weight s (T.cls (T.relative g h))) = 0 := by
  rw [T.counts g (weight s)]
  cases s <;> simp +decide [weight] <;> ring

theorem norm (s : Bool) (g : G) :
    (∑ h, weight s (T.cls (T.relative g h)) * weight s (T.cls (T.relative g h))) = 336 := by
  rw [T.counts g (fun i => weight s i * weight s i)]
  cases s <;> simp +decide [weight] <;> nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem mixed (g : G) :
    (∑ h, weight true (T.cls (T.relative g h)) * weight false (T.cls (T.relative g h))) = 0 := by
  rw [T.counts g (fun i => weight true i * weight false i)]
  simp +decide [weight]
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Table
namespace Six
variable {T : Table} {s : Bool} (a : Six T s)

def flat (g : G) : Square V := fun ik => a.R g ik.1 ik.2

theorem contraction (g h : G) : dot (a.flat g) (a.flat h) = weight s (T.cls (T.relative g h)) := by
  rw [dot,Fintype.sum_prod_type,← a.character]
  exact sum_congr rfl (fun i _ => a.orthogonal g h i i)

theorem identity (g : G) : dot (a.flat g) (a.flat g) = 6 := by
  rw [a.contraction,T.identity]
  norm_num [weight]

theorem total (i k : V) : (∑ g, a.R g i k) = 0 := by
  have h : dot (∑ g, a.flat g) (∑ g, a.flat g) = 0 := by
    rw [square_sum]
    simp only [a.contraction,T.zero,sum_const_zero]
  have q := dot_zero h (i,k)
  simpa only [sum_apply,flat] using q

end Six

def moment {T : Table} {s t : Bool} (a : Six T s) (b : Six T t) : Square (V × V) :=
  ∑ g, tensor (a.flat g) (b.flat g)

def law : Square (V × V) := fun ij =>
  56 * delta ij.1.1 ij.2.1 * delta ij.1.2 ij.2.2

theorem law_norm : dot law law = 336^2 := by
  simp [dot,law,delta,Fintype.sum_prod_type]
  norm_num

variable {T : Table} {s : Bool} (a : Six T s)

theorem law_component (g : G) : dot (tensor (a.flat g) (a.flat g)) law = 336 := by
  have h : dot (tensor (a.flat g) (a.flat g)) law = 56 * dot (a.flat g) (a.flat g) := by
    unfold dot
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro ik _
    rw [Fintype.sum_prod_type]
    simp [tensor,law,delta]
    ring
  rw [h,a.identity]
  norm_num

theorem law_match : dot (moment a a) law = 336^2 := by
  rw [moment,dot_sum]
  simp only [law_component a]
  norm_num

theorem moment_norm : dot (moment a a) (moment a a) = 336^2 := by
  unfold moment
  rw [square_sum]
  simp only [dot_tensor,a.contraction,T.norm]
  norm_num

theorem mixed_zero (b : Six T true) (c : Six T false) :
    dot (moment b c) (moment b c) = 0 := by
  unfold moment
  rw [square_sum]
  simp only [dot_tensor,b.contraction,c.contraction,T.mixed,sum_const_zero]

theorem same (i j k l : V) :
    ∑ g, a.R g i k * a.R g j l = 56 * delta i j * delta k l := by
  have z := dot_eq ((moment_norm a).trans (law_match a).symm)
    (law_norm.trans (law_match a).symm) ((i,k),(j,l))
  simpa only [moment,law,sum_apply,tensor,Six.flat] using z

theorem opposite (b : Six T true) (c : Six T false) (i j k l : V) :
    ∑ g, b.R g i k * c.R g j l = 0 := by
  have z := dot_zero (mixed_zero b c) ((i,k),(j,l))
  simpa only [moment,sum_apply,tensor,Six.flat] using z

#print axioms same
#print axioms opposite
end
end Klein.Stability.Symmetry
