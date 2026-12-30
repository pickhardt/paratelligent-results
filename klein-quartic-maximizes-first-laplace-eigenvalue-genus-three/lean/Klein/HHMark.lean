import HHGeometry
import HHPants

/-! # Labelling the original nineteen primitives

The labelled graph obtained by classification is a permutation of
the actual primitive indices. Its six designated edges give a cut
whose complementary pieces have the reference stars.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open Mark

def Named (g c q : L) : Prop :=
  (g = C0.g ∧ c = c0 ∧ q = q0) ∨ (g = C1.g ∧ c = c1 ∧ q = q1) ∨
  (g = C2.g ∧ c = c2 ∧ q = q2)

theorem Named.bound {g c q : L} (h : Named g c q) : ∀ i ∈ g, i < 64 := by
  rcases h with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> simp [C0.g,C1.g,C2.g]

theorem layoutFacts {g c q : L} (h : layout g c q = true) :
    c.length = 6 ∧ c.Nodup ∧ c ⊆ g ∧ q ⊆ g ∧ independent c = true ∧ independent q = true := by
  simp only [layout,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,len⟩,_⟩,nd⟩,sub⟩,dis⟩,dq⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  have s : c++q ⊆ g := fun _ hi => List.contains_iff_mem.mp (List.all_eq_true.mp sub _ hi)
  exact ⟨len,(List.nodup_append.mp nd).1,fun _ hi => s (List.mem_append_left _ hi),
    fun _ hi => s (List.mem_append_right _ hi),dis,dq⟩

variable {l : ℕ → ℝ} {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop} {g c q xs : L}
  {rank : ℕ → ℕ} {a : Surface l}

/-- The graph has now been read on the primitive indices. -/
structure Match (a : Surface l) (g c q : L) (rank : ℕ → ℕ) where
  placement : (g.map rank).Perm family
  layout : Pf.layout g c q = true
  meets : ∀ i ∈ g, ∀ j ∈ g, a.meet (rank i) (rank j) = if cross i j then 1 else 0
  cut : Pieces a.v rank c
  pants : ∀ p ∈ cut.rows, p.genus = 0 ∧ p.cuffs.length = 3
  stars : (cut.rows.map (Pieces.order c)).Perm (Mark.stars g c q)

namespace Match
variable (m : Match a g c q rank)
include m

theorem early (i : ℕ) (h : i ∈ g) : rank i < 19 :=
  List.mem_range.mp (m.placement.mem_iff.mp (List.mem_map_of_mem h))

theorem inject {i j : ℕ} (hi : i ∈ g) (hj : j ∈ g) (e : rank i = rank j) : i = j :=
  List.inj_on_of_nodup_map (m.placement.nodup_iff.mpr List.nodup_range) hi hj e

theorem disjoint {v w : ℕ} (hv : v ∈ q) (hw : w ∈ q) : a.meet (rank v) (rank w) = 0 := by
  obtain ⟨_,_,_,sub,_,d⟩ := layoutFacts m.layout
  have nc : cross v w = false := by
    simpa using (List.all_eq_true.mp (List.all_eq_true.mp d v hv) w hw)
  rw [m.meets v (sub hv) w (sub hw),if_neg (by simp [nc])]

end Match

namespace Geometry
variable (x : Geometry lam l torus)

def place (xs g : L) (i : ℕ) := rep family x.surface.v (indexMap xs g i)

theorem sectionRank (p : xs.Perm (first19 x.label)) (r : RigidOn xs g c q)
    {i : ℕ} (hi : i ∈ g) :
    x.place xs g i ∈ family ∧ x.label (x.place xs g i) = indexMap xs g i := by
  apply section_label
  apply p.mem_iff.mp
  simpa only [r.matching] using (List.mem_map_of_mem (f := indexMap xs g) hi)

theorem permute (p : xs.Perm (first19 x.label)) (r : RigidOn xs g c q)
    (nd : (first19 x.label).Nodup) : (g.map (x.place xs g)).Perm family := by
  let f := rep family x.surface.v
  have h : (first19 x.label).map f = family := by
    unfold first19
    rw [List.map_map]
    conv_rhs => rw [← List.map_id family]
    apply List.map_congr_left
    intro i hi
    obtain ⟨a,b⟩ := section_label (List.mem_map_of_mem (f := x.label) hi)
    exact List.inj_on_of_nodup_map nd a hi b
  have t := p.map f
  rw [h,← r.matching,List.map_map] at t
  exact t

theorem matched (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l) (hi : l 18 < 4.19)
    (p : xs.Perm (first19 x.label)) (r : RigidOn xs g c q) (nd : (first19 x.label).Nodup) :
    Nonempty (Match x.surface g c q (x.place xs g)) := by
  let rank := x.place xs g
  let s := (x.ribbon sys sorted).short sorted
  have h : Bounds l := ⟨sys,sorted,hi⟩
  have here (i) (u : i ∈ g) : rank i ∈ family := (x.sectionRank p r u).1
  have graph (i) (u : i ∈ g) (j) (v : j ∈ g) :
      cross (s.label (rank i)) (s.label (rank j)) = cross i j := by
    change cross (x.label (x.place xs g i)) (x.label (x.place xs g j)) = _
    rw [(x.sectionRank p r u).2,(x.sectionRank p r v).2]
    exact (positioned r.choice.1).2 i u j v
  have meets (i) (u : i ∈ g) (j) (v : j ∈ g) :
      x.surface.meet (rank i) (rank j) = if cross i j then 1 else 0 := by
    cases e : cross i j with
    | false => exact s.blank h (here i u) (here j v) ((graph i u j v).trans e)
    | true => exact s.once h (here i u) (here j v) ((graph i u j v).trans e)
  have perm := x.permute p r nd
  obtain ⟨len,nc,sub,_,d,_⟩ := layoutFacts r.layoutOk
  have inj : (c.map rank).Nodup := nc.map_on (by
    intro i u j v e
    exact List.inj_on_of_nodup_map (perm.nodup_iff.mpr List.nodup_range) (sub u) (sub v) e)
  have embedded (i) (u : i ∈ c) : x.surface.simple (rank i) := s.simple h _ (here i (sub u))
  have dis (i) (u : i ∈ c) (j) (v : j ∈ c) : x.surface.meet (rank i) (rank j) = 0 := by
    have b : cross i j = false := by
      simpa using (List.all_eq_true.mp (List.all_eq_true.mp d i u) j v)
    rw [meets i (sub u) j (sub v),if_neg (by simp [b])]
  obtain ⟨w⟩ := x.top.cut rank c inj embedded dis
  refine ⟨⟨perm,r.layoutOk,meets,w,(w.pants len).2,w.tetrahedral len r.pants ?_ nc⟩⟩
  intro t ht i u
  exact (graph t ht i (sub u)).symm.trans (crossing _ _)

#print axioms matched
end Geometry
end
end Klein.Primitive
