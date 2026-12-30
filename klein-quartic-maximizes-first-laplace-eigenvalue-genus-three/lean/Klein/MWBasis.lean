import MWTorus
import MCGeometry
/-! Binary dependence in a rank-two symplectic summand forces a
separating curve or a homologous pair. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

variable {lam : ℝ} {W : Primitive.Weak lam C.Point} {A : Area W}

open Klein.Pf.Homology
abbrev Slope := ℤ × ℤ
def wedge (x y : Slope) := x.1*y.2-x.2*y.1
def even2 (x : Slope) := x.1%2 = 0 ∧ x.2%2 = 0
theorem parallel {x y : Slope} (h : wedge x y = 0) : even2 x ∨ even2 y ∨ even2 (x+y) := by
  have q : x.1%2 * (y.2%2) %2 = x.2%2 * (y.1%2) %2 := by
    rw [← Int.mul_emod, ← Int.mul_emod,sub_eq_zero.mp h]
  simp only [even2, Prod.fst_add, Prod.snd_add]
  rcases (show x.1%2 = 0 ∨ x.1%2 = 1 by omega) with h|h <;>
    rcases (show x.2%2 = 0 ∨ x.2%2 = 1 by omega) with j|j <;>
    simp only [h,j,zero_mul,one_mul] at q <;> omega

def embed (a b : Coordinates) (x : Slope) : Coordinates := fun t => x.1*a t+x.2*b t
theorem even_embed {x : Slope} (a b : Coordinates) (h : even2 x) (t : Fin 6) :
    embed a b x t % 2 = 0 := by
  unfold embed
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod x.2, h.1, h.2]
  simp

theorem symplectic {a b : Coordinates} (h : intersection a b = 1) (x y : Slope) :
    intersection (embed a b x) (embed a b y) = wedge x y := by
  unfold intersection at *
  unfold embed wedge
  linear_combination (x.1*y.2-x.2*y.1)*h

theorem reverse_wedge (x y : Slope) : wedge y x = -wedge x y := by unfold wedge;ring
def adjacent (x y : Slope) := (wedge x y).natAbs = 1
theorem adjacent.symm {x y : Slope} (h : adjacent x y) : adjacent y x := by
  unfold adjacent;rw [reverse_wedge x y,Int.natAbs_neg];exact h

theorem farey {x y z : Slope} (a : adjacent x y) (b : adjacent x z) (c : adjacent y z) :
    z = x+y ∨ z = -(x+y) ∨ z = x-y ∨ z = -(x-y) := by
  have e : wedge x y * z.1 = wedge z y * x.1 + wedge x z * y.1 := by unfold wedge;ring
  have f : wedge x y * z.2 = wedge z y * x.2 + wedge x z * y.2 := by unfold wedge;ring
  have d {u v : Slope} (p : adjacent u v) : wedge u v = 1 ∨ wedge u v = -1 := by
    unfold adjacent at p;omega
  simp only [Prod.mk.injEq,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    Prod.fst_sub,Prod.snd_sub]
  rcases d a with i|i <;> rcases d b with j|j <;> rcases d c.symm with k|k <;>
    rw [i,j,k] at e f <;> omega
#print axioms farey

end Window
end
end Klein.Spline.Deck.Patches
