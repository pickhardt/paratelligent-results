import TreeCore
import BoxSeven
/-! Preorder certificates for the seven omitted-pair cases. Each split
bisects exactly. A leaf either checks the target radii, or supplies a sparse
list of nonnegative integer multipliers on the affine trace inequalities. -/

namespace Klein.Play
open Klein.Box
set_option maxHeartbeats 2200000

namespace Machine
variable {C : Type} (z : Machine C)

structure Valid (a : Chart) (rel : C → Cell → Prop) : Prop where
  start : rel z.initial (root binary)
  step : ∀ u b, rel u b → ∀ i, ∃ t, rel (z.left u i) (b.left i t) ∧
    rel (z.right u i) (b.right i t)
  finish : ∀ u b, rel u b → z.accept u = true → Target binary b
  cut : ∀ u b, rel u b → ∀ w, z.reject u w = true → a.Tree binary b
variable {z} {a : Chart} {rel : C → Cell → Prop}

theorem run (ok : z.Valid a rel) (p : Plan) (u : C) (b : Cell) (h : rel u b)
    (k : ℕ) (e : z.runPlan u k p = true) : a.Tree binary b := by
  induction p generalizing u b k with
  | accept => exact .accept b (ok.finish u b h e)
  | cut ws => exact ok.cut u b h ws e
  | fork i l r ihl ihr =>
    obtain ⟨v,hl,hr⟩ := ok.step u b h i
    rw [runPlan, both] at e
    have ef : (z.runPlan (z.right u i) (k+1) r && z.runPlan (z.left u i) (k+1) l) = true := by
      split at e <;> exact e
    obtain ⟨er,el⟩ := (Bool.and_eq_true _ _).mp ef
    exact Chart.Tree.split _ _ v (ihl _ _ hl _ el) (ihr _ _ hr _ er)

theorem sound (ok : z.Valid a rel) {xs : List ℕ} (e : z.check xs = true) :
    a.Tree binary (root binary) := by
  unfold check at e
  split at e
  · exact run ok _ _ _ ok.start _ e
  · contradiction
end Machine
end Klein.Play
