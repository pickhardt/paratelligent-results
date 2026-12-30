import MCRibbon
/-! # Pulling the complement back along a finite enumeration -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

end Darts

namespace Complement
variable {v : ℕ → Coordinates} {c : L} {rank : ℕ → ℕ}

def rename (f : ℕ → ℕ) (x : Flag) : Flag := (f x.1,x.2)
def transport (f : ℕ → ℕ) (r : Region) : Region where
  genus := r.genus
  flags := r.flags.map (rename f)
  area := r.area
  positive := r.positive
  gb := by simp [r.gb]

def relabel (n : (c.map rank).Nodup) (q : Complement v id (c.map rank)) :
    Complement v rank c := by
  let f := Function.invFunOn rank {i | i ∈ c}
  have rb {x : ℕ} (h : x ∈ c) : f (rank x) = x :=
    (show Set.InjOn rank {i | i ∈ c} from List.inj_on_of_nodup_map n).leftInvOn_invFunOn h
  have eq (b : Bool) : (((c.map rank).map (fun i => (i,b))).map (rename f)) =
      c.map (fun i => (i,b)) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun x hx => Prod.ext (rb hx) rfl)
  refine ⟨q.cells.map (transport f),?_,?_,?_⟩
  · rw [List.map_map]
    exact q.area
  · have u := q.copies.map (rename f)
    rw [List.map_append,eq,eq,List.map_flatten,List.map_map] at u
    rw [List.map_map]
    exact u
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  change ((s.flags.map (rename f)).map (orient v rank)).sum = 0
  rw [List.map_map,←q.closed _ hs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have t := q.copies.mem_iff.mp (List.mem_flatten.mpr
    ⟨s.flags,List.mem_map.mpr ⟨s,hs,rfl⟩,hx⟩)
  have hx' : x.1 ∈ c.map rank := by
    rcases List.mem_append.mp t with u|u <;>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u <;> exact hi
  obtain ⟨i,hi,e⟩ := List.mem_map.mp hx'
  simp [Function.comp_def,orient,rename,← e,rb hi]

#print axioms relabel
end Complement
end
end Klein.Primitive.Lifted
