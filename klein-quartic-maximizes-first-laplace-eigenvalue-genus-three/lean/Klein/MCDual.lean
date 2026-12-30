import MCGraph
/-! # Mod-two testing via closed walks of the cut graph -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

end Darts
namespace Passage

structure Network (v : ℕ → Coordinates) (c : L) where
  g : ℕ → Bool → ℕ
  base : ℕ
  connected : ∀ i ∈ c, ∀ b, ∃ w, Walk c g base (g i b) w
  period : ∀ w, Walk c g base base w → ∃ z, ∀ j ∈ c,
    intersection z (v j) = (w.map (count j)).sum

namespace Network
variable {v : ℕ → Coordinates} {c : L} (q : Network v c)

open Classical in
def path (s : ℕ) := if h : ∃ w, Walk c q.g q.base s w then h.choose else []

theorem reach {i : ℕ} (h : i ∈ c) (b : Bool) :
    Walk c q.g q.base (q.g i b) (q.path (q.g i b)) := by
  have p := q.connected i h b
  rw [path,dif_pos p]
  exact p.choose_spec

def tour (i : ℕ) :=
  q.path (q.g i false) ++ ((i,false) :: back (q.path (q.g i true)))

theorem closed {i : ℕ} (h : i ∈ c) : Walk c q.g q.base q.base (q.tour i) :=
  join (q.reach h false) (.step h rfl (backwards (q.reach h true)))

def basis (i : ℕ) := if h : i ∈ c then (q.period _ (q.closed h)).choose else 0

theorem total {i : ℕ} (h : i ∈ c) (n : c.Nodup) :
    intersection (q.basis i) (c.map v).sum = ((q.tour i).map turn).sum := by
  change form (q.basis i) (c.map v).sum = _
  rw [map_list_sum,List.map_map,←evaluate n (q.closed h)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [basis,dif_pos h]
  exact (q.period _ (q.closed h)).choose_spec j hj

def dual (n : c.Nodup) : Dual v c where
  adjacent := q.g
  steps s := (q.path s).length
  cycle := q.basis
  pairing i h := by
    rw [q.total h n,parity]
    simp only [tour,back,List.length_append,List.length_cons,List.length_map,List.length_reverse]
    omega

#print axioms dual
end Network
end Passage
end
end Klein.Primitive.Lifted
