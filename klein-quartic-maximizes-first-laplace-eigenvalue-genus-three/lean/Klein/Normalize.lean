import Pfaffian
namespace Klein.Seed
open Klein.Pf
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def act (m x : Nat) := (m >>> (6*x)) &&& 63
def table (m : Nat) : Bool :=
  (List.range 64).all fun x =>
    (act m x / 8 == 0) == (x / 8 == 0) &&
    ((1 ≤ act m x && act m x ≤ 6) == (1 ≤ x && x ≤ 6)) &&
    (List.range 64).all fun y =>
      ((act m x == act m y) == (x == y)) &&
      (act m (x ^^^ y) == (act m x ^^^ act m y)) &&
      (cross (act m x) (act m y) == cross x y) &&
      ((act m x / 8 == act m y / 8) == (x / 8 == y / 8))
