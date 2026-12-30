import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The first variation in the reflection bases

Write a symmetric compression in the order xx, yy, zz, yz, zx, xy.
The three reflections act on first modes by (x,-y,z), (y,x,z),
(-z,y,-x). On Q⁻ they act by (x,-y,z), (y,x,-z), (z,-y,x).
Their negatives give Q⁺. These data force a single signed tensor on Q⁺
and force the entire Q⁻ tensor to vanish. -/

namespace Bolza.First
noncomputable section
set_option maxHeartbeats 2000000

abbrev V := Fin 3 → ℝ

def sq (u : V) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

structure Quad where
  xx : ℝ
  yy : ℝ
  zz : ℝ
  yz : ℝ
  zx : ℝ
  xy : ℝ

namespace Quad

def flip (A : Quad) : Quad := ⟨-A.xx,-A.yy,-A.zz,-A.yz,-A.zx,-A.xy⟩

def r₁ (A : Quad) : Quad := ⟨A.xx,A.yy,A.zz,-A.yz,A.zx,-A.xy⟩
def r₂ (A : Quad) : Quad := ⟨A.yy,A.xx,A.zz,A.zx,A.yz,A.xy⟩
def r₃ (A : Quad) : Quad := ⟨A.zz,A.yy,A.xx,-A.xy,A.zx,-A.yz⟩

def eval (A : Quad) (u : V) : ℝ :=
  A.xx * u 0 ^ 2 + A.yy * u 1 ^ 2 + A.zz * u 2 ^ 2 +
  2 * (A.yz * u 1 * u 2 + A.zx * u 2 * u 0 + A.xy * u 0 * u 1)

def trace (A : Quad) := A.xx + A.yy + A.zz
def frobSq (A : Quad) :=
  A.xx^2 + A.yy^2 + A.zz^2 + 2*(A.yz^2 + A.zx^2 + A.xy^2)

def vec (x y z : ℝ) : V := fun i => if i = 0 then x else if i = 1 then y else z

@[simp] theorem vec_x (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] theorem vec_y (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] theorem vec_z (x y z : ℝ) : vec x y z 2 = z := rfl

theorem conjugate (A : Quad) (u : V) :
    A.r₁.eval u = A.eval (vec (u 0) (-u 1) (u 2)) ∧
    A.r₂.eval u = A.eval (vec (u 1) (u 0) (u 2)) ∧
    A.r₃.eval u = A.eval (vec (-u 2) (u 1) (-u 0)) := by
  norm_num [eval,r₁,r₂,r₃]
  all_goals repeat' apply And.intro
  all_goals ring

end Quad

/-- The three coefficient matrices, one for each deformation axis. -/
structure Triple where
  X : Quad
  Y : Quad
  Z : Quad

namespace Triple

def sum (D : Triple) (v : V) (p : Quad → ℝ) :=
  v 0 * p D.X + v 1 * p D.Y + v 2 * p D.Z

/-- Reflection covariance of the compression on the even triple. -/
structure Even (D : Triple) : Prop where
  one : D.X.r₁ = D.X.flip ∧ D.Y.r₁ = D.Y ∧ D.Z.r₁ = D.Z.flip
  two : D.X.r₂ = D.Y.flip ∧ D.Y.r₂ = D.X.flip ∧ D.Z.r₂ = D.Z
  three : D.X.r₃ = D.Z.flip ∧ D.Y.r₃ = D.Y ∧ D.Z.r₃ = D.X.flip

/-- Reflection covariance of the compression on the odd triple. -/
structure Odd (D : Triple) : Prop where
  one : D.X.r₁ = D.X ∧ D.Y.r₁ = D.Y.flip ∧ D.Z.r₁ = D.Z
  two : D.X.r₂ = D.Y ∧ D.Y.r₂ = D.X ∧ D.Z.r₂ = D.Z.flip
  three : D.X.r₃ = D.Z ∧ D.Y.r₃ = D.Y.flip ∧ D.Z.r₃ = D.X

def template (k : ℝ) : Triple :=
  ⟨⟨0,0,0,k,0,0⟩, ⟨0,0,0,0,-k,0⟩, ⟨0,0,0,0,0,k⟩⟩

theorem template_even (k : ℝ) : (template k).Even := by
  constructor <;> simp [template,Quad.r₁,Quad.r₂,Quad.r₃,Quad.flip]

theorem Even.rigid {D : Triple} (a : D.Even) : D = template D.X.yz := by
  obtain ⟨⟨x,y,z,d,e,f⟩,B,C⟩ := D
  have r := a.one.1
  have s := a.one.2.1
  have eqB' := a.two.1
  have eqC' := a.three.1
  cases B
  cases C
  simp only [Quad.r₁,Quad.r₂,Quad.r₃,Quad.flip,Quad.mk.injEq] at r s eqB' eqC'
  simp only [template,Triple.mk.injEq,Quad.mk.injEq]
  obtain ⟨_,_,_,_,_,_⟩ := eqB'
  obtain ⟨_,_,_,_,_,_⟩ := eqC'
  obtain ⟨_,_,_,_,_,_⟩ := r
  obtain ⟨_,_,_,_,_,_⟩ := s
  refine ⟨⟨?_,?_,?_,trivial,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith

theorem Odd.rigid {D : Triple} (a : D.Odd) : D = template 0 := by
  obtain ⟨⟨x,y,z,d,e,f⟩,B,C⟩ := D
  have r := a.one.1
  have s := a.one.2.1
  have h := a.two.2.2
  have eqB := a.two.1
  have eqC := a.three.1
  cases B
  cases C
  simp only [Quad.r₁,Quad.r₂,Quad.r₃,Quad.flip,Quad.mk.injEq] at r s h eqB eqC
  simp only [template,Triple.mk.injEq,Quad.mk.injEq]
  obtain ⟨_,_,_,_,_,_⟩ := eqB
  obtain ⟨_,_,_,_,_,_⟩ := eqC
  obtain ⟨_,_,_,_,_,_⟩ := r
  obtain ⟨_,_,_,_,_,_⟩ := s
  obtain ⟨_,_,_,_,_,_⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;> linarith

end Triple
end
end Bolza.First

namespace Bolza.First
noncomputable section
set_option maxHeartbeats 2000000

/-- The coefficient c is a third of the signed contraction against the
axis basis. The reflection equations concern basis coefficients only. -/
structure Compression (c : ℝ) where
  plus : Triple
  minus : Triple
  even : plus.Even
  odd : minus.Odd
  coeff : plus.Z.xy + plus.X.yz - plus.Y.zx = 3*c

namespace Compression

variable {c : ℝ} (D : Compression c)

def entry (v w : V) (p : Quad → ℝ) : ℝ := D.plus.sum v p + D.minus.sum w p

def matrix (v w : V) : Quad :=
  ⟨D.entry v w Quad.xx, D.entry v w Quad.yy, D.entry v w Quad.zz,
   D.entry v w Quad.yz, D.entry v w Quad.zx, D.entry v w Quad.xy⟩

def eval (v w u : V) : ℝ := (D.matrix v w).eval u

theorem normal (v w : V) :
    D.matrix v w = ⟨0,0,0,c*v 0,-c*v 1,c*v 2⟩ := by
  have h := D.coeff
  rw [D.even.rigid] at h
  simp only [Triple.template] at h
  have he : D.plus = Triple.template c := D.even.rigid.trans (congrArg _ (by linarith))
  unfold matrix entry
  rw [he,D.odd.rigid]
  simp [Triple.template,Triple.sum,mul_comm]

theorem trace (v w : V) : (D.matrix v w).trace = 0 := by
  rw [D.normal]
  simp [Quad.trace]

theorem frobenius (v w : V) : (D.matrix v w).frobSq = 2*c^2*sq v := by
  rw [D.normal]
  unfold Quad.frobSq sq
  dsimp only
  ring

theorem formula (v w u : V) :
    D.eval v w u =
      2 * (c*v 0 * u 1 * u 2 + (-c*v 1) * u 2 * u 0 + c*v 2 * u 0 * u 1) := by
  rw [eval,D.normal]
  simp [Quad.eval]

#print axioms normal
#print axioms trace
#print axioms frobenius
#print axioms formula
end Compression
end
end Bolza.First
