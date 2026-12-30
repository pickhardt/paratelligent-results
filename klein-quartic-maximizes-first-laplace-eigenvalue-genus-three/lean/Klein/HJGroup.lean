import HJCharacter
import ColumnTransport
import Mathlib.Data.Fin.Tuple.Basic
/-! # The projective table used by the numerical column

The nine classes are read off from the invariant tr²/det modulo
seven, separating the identity and the two involution classes. The
first order-eight class agrees with the mirror transport list. -/
namespace Klein.Stability.Symmetry.Projective
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000

def label (g : Klein.Column.G) : Fin 9 :=
  if g = ⟨1,0,0,1⟩ then 0 else
  if (g.a+g.d)^2%7 = (6*g.det)%7 then 7 else
  match (g.a+g.d)^2 * Klein.Column.inv g.det % 7 with
    | 0 => if g.sign then 1 else 2
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 6
    | _ => 8

def names := Klein.Column.group.map label

theorem length : names.length = 336 := by decide +kernel

theorem inventory : (List.finRange 9).map (fun i => names.count i) =
    [1,21,28,56,42,56,48,42,42] := by decide +kernel

theorem chosen : Klein.Column.group.filter (fun g => label g == 7) = Klein.Column.class8 :=
  by decide +kernel

def cls (i : G) := names.get (i.cast length.symm)

theorem read : (List.finRange 336).map cls = names := by
  apply List.ext_getElem (by simp [length])
  intro i hi hj
  simp [cls]

private theorem collect (u : List (Fin 9)) (f : Fin 9 → ℝ) :
    (u.map f).sum = ∑ i, (u.count i:ℝ) * f i := by
  induction u with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [List.count_cons,add_mul,sum_add_distrib,add_comm]

private theorem listing {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, f i) = ((List.finRange n).map f).sum := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem weighted (f : Fin 9 → ℝ) :
    (∑ h, f (cls h)) = f 0 + 21*f 1 + 28*f 2 + 56*f 3 + 42*f 4 + 56*f 5 +
      48*f 6 + 42*f 7 + 42*f 8 := by
  have h : (∑ j, f (cls j)) = (names.map f).sum := by
    rw [listing,← read,List.map_map]
    rfl
  rw [h,collect,listing]
  have d : List.finRange 9 = [0,1,2,3,4,5,6,7,8] := by decide
  have e := inventory
  rw [d] at e ⊢
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,_⟩ := e
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  norm_num
  ring

/-- Number the matrices by the column enumeration. A relative
translation permutes them and sends its base element to the identity. -/
def table (L : G → Equiv.Perm G) (e : ∀ g, L g g = 0) : Table where
  relative g h := L g h
  cls := cls
  identity g := by rw [e]; decide +kernel
  counts g f := (Equiv.sum_comp (L g) (fun h => f (cls h))).trans (weighted f)

#print axioms inventory
#print axioms table
end
end Klein.Stability.Symmetry.Projective
