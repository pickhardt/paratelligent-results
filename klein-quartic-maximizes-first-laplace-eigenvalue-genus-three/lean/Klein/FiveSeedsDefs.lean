import Buckets
/-!
# Stabilizer of five labels

The action is on packed six-bit labels, with the same encoding as in
`Klein.Seed.act`. Only the first five labels must be preserved as a set.
-/
namespace Klein.Five
open Seed Pf

def base5 : List Nat := [1,2,3,4,5]
def triples : List (List Nat) := [[8,10,12],[16,17,22],[48,49,54],[16,17,20]]
def pairs : List (List Nat) := [[16,17],[16,20],[16,21],[16,22],[16,23]]

def table5 (m : Nat) : Bool :=
  (List.range 64).all fun x =>
    (act m x / 8 == 0) == (x / 8 == 0) &&
    ((1 ≤ act m x && act m x ≤ 5) == (1 ≤ x && x ≤ 5)) &&
    (List.range 64).all fun y =>
      ((act m x == act m y) == (x == y)) &&
      (act m (x ^^^ y) == (act m x ^^^ act m y)) &&
      (cross (act m x) (act m y) == cross x y) &&
      ((act m x / 8 == act m y / 8) == (x / 8 == y / 8))
end Klein.Five
