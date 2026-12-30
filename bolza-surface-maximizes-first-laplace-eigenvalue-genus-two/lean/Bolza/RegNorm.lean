import RegBase
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Sorting and collecting sparse monomials

A left fold keeps the most recent key at the front of the accumulator.
A single reversal restores ascending lexicographic order. Soundness does
not depend on the order, only on preservation of the sum. -/
namespace Bolza.Cert

private def leTerm (a b : Term) : Bool :=
  a.1.1 < b.1.1 || (a.1.1 == b.1.1 &&
    (a.1.2.1 < b.1.2.1 || (a.1.2.1 == b.1.2.1 && a.1.2.2 ≤ b.1.2.2)))

private def push (k : Key) (c : ℚ) (p : Poly) : Poly :=
  if c = 0 then p else (k,c) :: p

private def collect (p : Poly) (t : Term) : Poly :=
  match p with
  | [] => push t.1 t.2 []
  | u :: r => if t.1 = u.1 then push t.1 (t.2 + u.2) r else push t.1 t.2 p

def norm (p : Poly) : Poly := ((p.mergeSort leTerm).foldl collect []).reverse

variable (x y s : ℝ)

private theorem val_push (k : Key) (c : ℚ) (p : Poly) :
    val x y s (push k c p) = atom x y s (k,c) + val x y s p := by
  unfold push
  split
  next h => simp [atom,h]
  next => simp [val]

private theorem val_collect (p : Poly) (t : Term) :
    val x y s (collect p t) = atom x y s t + val x y s p := by
  cases p with
  | nil => exact val_push x y s _ _ _
  | cons u r =>
    simp only [collect]
    split
    next e => rw [val_push]; simp [val,atom,e,mul_add,add_assoc]
    next => exact val_push x y s _ _ _

private theorem val_fold (p q : Poly) :
    val x y s (p.foldl collect q) = val x y s p + val x y s q := by
  induction p generalizing q with
  | nil => simp [val]
  | cons t r ih =>
    rw [List.foldl_cons,ih,val_collect]
    simp [val,add_assoc,add_left_comm]

theorem val_norm (x y s : ℝ) (p : Poly) : val x y s (norm p) = val x y s p := by
  have perm {a b : Poly} (e : List.Perm a b) : val x y s a = val x y s b :=
    (e.map (atom x y s)).sum_eq
  rw [norm,perm (List.reverse_perm _),val_fold,perm (List.mergeSort_perm p leTerm)]
  simp [val]

#print axioms val_norm
end Bolza.Cert
