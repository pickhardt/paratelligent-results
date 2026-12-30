import BCellAnnulus

/-! # Incidences counted with multiplicity
Partition the list of boundary occurrences before applying the
geodesic labels. No injectivity of the labels is assumed. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000
open scoped Classical

theorem split_occurrences {B Y : Type} (f : B → Y) (s : List B) (r : List Y)
    (d : r.Nodup) (h : ∀ b ∈ s, f b ∈ r) :
    ((r.map fun y => s.filter fun b => decide (f b = y)).flatten).Perm s := by
  induction r generalizing s with
  | nil =>
    have n : s = [] := by
      cases s with
      | nil => rfl
      | cons b s => exact (List.not_mem_nil (h b List.mem_cons_self)).elim
    simp [n]
  | cons y r ih =>
    obtain ⟨ny,nd⟩ := List.nodup_cons.mp d
    let t := s.filter fun b => !(decide (f b = y))
    have g := ih t nd (by
      intro b hb
      obtain ⟨x,a⟩ := List.mem_filter.mp hb
      exact (List.mem_cons.mp (h b x)).resolve_left (by simpa using a))
    have k : (r.map fun z => t.filter fun b => decide (f b = z)) =
        r.map fun z => s.filter fun b => decide (f b = z) := by
      apply List.map_congr_left
      intro z hz
      dsimp [t]
      rw [List.filter_filter]
      congr 1
      funext b
      by_cases e : f b = z
      · have ne : z ≠ y := fun q => ny (q ▸ hz)
        simp [e,ne]
      · simp [e]
    rw [k] at g
    rw [List.map_cons,List.flatten_cons]
    exact (g.append_left _).trans (List.filter_append_perm (fun b => decide (f b = y)) s)

namespace Collars
variable {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (p : Collars A (Fin n))

def pieces := ((List.finRange n).map p.adj).dedup

theorem unique : p.pieces.Nodup := List.nodup_dedup _

theorem all [LocallyConnectedSpace X] (c : IsPreconnected (univ : Set X))
    (u : Exterior A) : u ∈ p.pieces := by
  obtain ⟨i,rfl⟩ := p.onto c u
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)

def rims (u : Exterior A) := (List.finRange n).filter fun b => decide (p.adj b = u)

theorem at_rim {u : Exterior A} {b : Fin n} : b ∈ p.rims u ↔ p.adj b = u := by
  simp [rims]

theorem split (l : Fin n → ℕ) :
    (p.pieces.map fun u => (p.rims u).map l).flatten.Perm ((List.finRange n).map l) := by
  have h := split_occurrences p.adj (List.finRange n) p.pieces p.unique (by
    intro b h
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨_,h,rfl⟩))
  simpa only [List.map_flatten,List.map_map,Function.comp_def,rims] using h.map l

#print axioms split
end Collars
end
end Klein.Primitive.Lifted.Darts
