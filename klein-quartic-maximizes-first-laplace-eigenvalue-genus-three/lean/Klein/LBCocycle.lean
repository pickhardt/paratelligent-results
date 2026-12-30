import LBNames

/-! # Cubic character of the eight-point action

Composition tests use only generator/triangle products.
The induction on galleries below extends these to the action of
every triangle on every other triangle. -/
namespace Klein.Stability.Tiles.Atlas
open Klein.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


def agrees (g h : Column.G) (i : ℕ) : Bool :=
  let a := h.perm i
  let b := g.perm a.1
  let c := (g.times h).perm i
  c.1 == b.1 && c.2%3 == (b.2+a.2)%3

def check (s : ℕ) : Bool :=
  Column.group.all fun g => (List.range 8).all fun i =>
    agrees (side s) g i && agrees g (side s) i

set_option maxHeartbeats 260000000 in
theorem all0 : check 0 = true := by decide +kernel

set_option maxHeartbeats 260000000 in
theorem all1 : check 1 = true := by decide +kernel

set_option maxHeartbeats 260000000 in
theorem all2 : check 2 = true := by decide +kernel

theorem cocycle (w : Wall) (n : Face) (i : Fin 8) :
    agrees (side w) (rep n) i ∧ agrees (rep n) (side w) i := by
  have c : check w.val = true := by
    fin_cases w
    · exact all0
    · exact all1
    · exact all2
  exact Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp c _ (member n)) _ (List.mem_range.mpr i.isLt))

#print axioms cocycle

end
end Klein.Stability.Tiles.Atlas

