import Pfaffian
namespace Klein.Pf.C8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def g : List Nat := [1, 2, 3, 4, 5, 6, 8, 10, 17, 20, 24, 31, 32, 34, 40, 48, 55, 59, 62]
def ts : List (List Nat) := [[1, 2, 3, 4, 8, 17, 31, 32], [1, 2, 3, 4, 8, 17, 32, 59], [1, 2, 4, 6, 8, 17, 32, 48], [1, 2, 4, 6, 8, 17, 32, 59], [1, 2, 4, 8, 17, 20, 32, 34], [1, 2, 4, 8, 17, 20, 32, 59], [1, 2, 4, 8, 17, 31, 32, 34], [1, 2, 4, 8, 17, 31, 32, 48]]
theorem excluded : ∀ s, ¬ RankSix g s :=
  reject ts [0, 1, 2, 3, 4, 5, 6, 7] (by decide +kernel) (by decide +kernel)
#print axioms excluded
end Klein.Pf.C8
