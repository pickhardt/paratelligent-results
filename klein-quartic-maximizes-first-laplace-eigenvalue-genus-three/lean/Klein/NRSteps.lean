import NRTable
import NGTransport
/-! A rank certificate gives induction by left multiplication by the
three reflections. Incidence only has to be verified on this set. -/

namespace Klein.Stability.Symmetry.Fano
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000

open Tiles.Atlas Projective
open Klein.Column (group side)

def relation (x y : Vertex) : Bool × ℕ :=
  (decide (x.1 = y.1),if x.1 = y.1 then (if x.2 = y.2 then 1 else 0) else edge x y)

theorem readRelation (s : Bool) (x y : Vertex) :
    K s x y = if (relation x y).1 then ((relation x y).2:ℝ)-1/7
      else factor s * (((relation x y).2:ℝ)-3/7) := by
  simp [relation,K,delta]
  split_ifs <;> simp_all

set_option maxHeartbeats 95000000 in
theorem generator : ∀ k : Fin 3, ∀ x y, relation (act (side k) x) (act (side k) y) = relation x y := by
  decide +kernel

theorem left : ∀ t : Fin 3, ∀ g ∈ group, ∀ x,
    act ((side t).times g) x = act (side t) (act g x) := by
  intro t g hg
  have u : group.all (transition t) = true := by
    fin_cases t
    · exact first
    · exact second
    · exact third
  exact of_decide_eq_true (List.all_eq_true.mp u g hg)

theorem reflection_induction (p : Column.G → Prop) (b : p E0)
    (a : ∀ k : Fin 3, ∀ g ∈ group, p g → p ((side k).times g))
    (g : Column.G) (hg : g ∈ group) : p g := by
  by_cases e : g = E0
  · exact e.symm ▸ b
  have m := List.all_eq_true.mp desc g hg
  simp only [descent,Bool.or_eq_true,beq_iff_eq,e,false_or,Bool.and_eq_true,decide_eq_true_eq] at m
  let k : Fin 3 := ⟨step g,m.1.1⟩
  have v := times_mem (side k) g (wall k) hg
  have low : rank ((side k).times g) < rank g := m.1.2
  have u := a k _ v (reflection_induction p b a _ v)
  rw [← m.2]
  exact u
termination_by rank g
decreasing_by exact low

theorem preserve (s : Bool) (g : Column.G) (hg : g ∈ group) (x y : Vertex) :
    K s (act g x) (act g y) = K s x y := by
  refine reflection_induction (fun m => K s (act m x) (act m y) = K s x y) ?_ ?_ g hg
  · simp only [base]
  · intro k g hg ih
    rw [left k g hg,left k g hg,← ih]
    rw [readRelation s (act (side k) _),readRelation s (act g x) (act g y)]
    simp only [generator]

set_option maxHeartbeats 20000000 in
theorem neutral : ∀ i : Face, E0.times (Tiles.Atlas.rep i) = Tiles.Atlas.rep i := by decide +kernel

theorem compose (g h : Column.G) (hg : g ∈ group) (hh : h ∈ group) (x : Vertex) :
    act (g.times h) x = act g (act h x) := by
  refine reflection_induction (fun m => act (m.times h) x = act m (act h x)) ?_ ?_ g hg
  · obtain ⟨l,r⟩ := decode _ hh
    have n := neutral ⟨index h,l⟩
    change E0.times (Tiles.Atlas.rep (index h)) = Tiles.Atlas.rep (index h) at n
    rw [r] at n
    rw [n,base]
  · intro k g hg ih
    rw [times_assoc _ _ _ (wall k) hg hh,left k _ (times_mem g h hg hh),left k _ hg,ih]

#print axioms preserve
#print axioms compose

end
end Klein.Stability.Symmetry.Fano

