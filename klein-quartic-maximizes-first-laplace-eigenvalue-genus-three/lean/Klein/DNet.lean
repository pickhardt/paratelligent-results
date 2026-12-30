import CMGlue
import DHull
import DPlane

/-! Local distance tests on a quotient by chains. -/
namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

theorem chord_dist (v : Corners) (x y : Hull) :
    chordCost v x y = dist (develop v x) (develop v y) := chord_develop v x y

abbrev Sheet := Fin 4 × Bool
def sheet (x : Raw) : Sheet := (x.1,x.2.1)
def view (p : Marking) (x : Raw) := develop (corners (width p) x.1) x.2.2
abbrev Free (p : Marking) (x y : Raw) := Chain (net p).leg x y 0

variable {p : Marking} {x y z : Raw}
theorem free_trans (h : Free p x y) (k : Free p y z) : Free p x z := by
  simpa only [add_zero] using Chain.join h k

theorem free_eq (h : Free p x y) : (net p).point x = (net p).point y :=
  dist_le_zero.mp ((net p).le h)

theorem direct (p : Marking) {x y : Raw} (h : sheet x = sheet y) :
    (net p).leg x y (dist (view p x) (view p y)) := by
  obtain ⟨v,b,s⟩ := x
  obtain ⟨w,c,t⟩ := y
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  change Leg (width p) (shift p) _ _ (dist (develop _ s) (develop _ t))
  rw [← chord_dist]
  exact .inside ..

theorem direct_zero (h : sheet x = sheet y) (k : view p x = view p y) : Free p x y := by
  have e := direct p h
  rw [k,dist_self] at e
  exact .one e

theorem uniform_finite {ι : Type} [Finite ι] {P : ι → ℝ → Prop}
    (small : ∀ i a b, a ≤ b → P i b → P i a) (h : ∀ i, ∃ r, 0 < r ∧ P i r) :
    ∃ r, 0 < r ∧ ∀ i, P i r := by
  classical
  choose r hr hp using h
  letI := Fintype.ofFinite ι
  by_cases H : Nonempty ι
  · obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i,hr i,fun j => small _ _ _ (hi j (Finset.mem_univ j)) (hp j)⟩
  · exact ⟨1,zero_lt_one,fun i => (H ⟨i⟩).elim⟩

namespace Chain
variable {X : Type} {N : Net X} {r : ℝ}

theorem test {F : X → ℝ}
    (step : ∀ {u v s}, N.leg u v s → F v ≤ F u + s ∧ F u ≤ F v + s)
    {u v : X} (h : Chain N.leg u v r) : F v ≤ F u + r ∧ F u ≤ F v + r := by
  induction h with
  | stay => simp
  | one a => exact step a
  | back _ a => exact a.symm
  | join _ _ a b => constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem bound {F : X → ℝ}
    (step : ∀ {u v s}, N.leg u v s → F v ≤ F u + s ∧ F u ≤ F v + s)
    (u v : X) : F v - F u ≤ N.gap u v := by
  refine le_csInf (N.connected u v : (N.costs u v).Nonempty) ?_
  intro s h
  exact sub_le_iff_le_add'.mpr (test step (show Chain N.leg u v s from h)).1

end Chain

#print axioms Chain.bound
end
end Klein.Hexagonal
