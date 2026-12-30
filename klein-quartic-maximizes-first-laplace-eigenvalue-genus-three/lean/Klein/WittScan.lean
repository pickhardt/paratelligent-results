import WittMoves
namespace Klein.Witt
open Klein.Pf
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- The extension step fixes the basis vectors already selected. For
a new label x and target t, use an intermediate vector u and apply two
transvections with directions x+u and u+t. -/
def directions (x t u : Nat) := [x ^^^ u,u ^^^ t]

def extendCheck (fixed : List Nat) (t : Nat) : Bool :=
  (List.range 64).all fun x =>
    !(t ≤ x && fixed.all (fun y => !cross x y)) ||
    (List.range 64).any fun u =>
      let a := applyWord (directions x t u)
      (a x == t) && fixed.all (fun y => a y == y)

theorem step1 : extendCheck [] 1 = true := by decide +kernel
theorem step2 : extendCheck [1] 2 = true := by decide +kernel
theorem step4 : extendCheck [2,1] 4 = true := by decide +kernel

theorem lowBits : (List.range 64).all (fun x =>
    cross x 1 || cross x 2 || cross x 4 || x < 8) = true := by decide +kernel

/-- Elementary binary row operations on the low three bits can be
implemented by triples of transvections. Each word below is checked
on the required labels. -/
def words5 : List (List Nat) :=
  [[2, 8, 10, 4, 16, 20],
   [1, 16, 17, 2, 8, 10, 4, 16, 20],
   [4, 8, 12, 2, 32, 34],
   [1, 32, 33, 4, 8, 12, 2, 32, 34],
   [2, 8, 10, 4, 8, 12],
   [1, 16, 17, 2, 8, 10, 4, 8, 12],
   [4, 16, 20],
   [1, 16, 17, 2, 32, 34, 4, 8, 12],
   [4, 16, 20, 2, 8, 10],
   [1, 16, 17, 1, 32, 33, 4, 8, 12],
   [1, 16, 17, 4, 8, 12],
   [2, 32, 34, 4, 8, 12],
   [1, 16, 17, 4, 16, 20, 2, 8, 10],
   [4, 8, 12],
   [1, 32, 33, 4, 8, 12],
   [2, 32, 34],
   [1, 16, 17, 1, 32, 33, 2, 8, 10],
   [1, 32, 33, 2, 8, 10],
   [2, 8, 10],
   [1, 16, 17, 2, 8, 10],
   []]

def words6 : List (List Nat) :=
  [[2, 8, 10, 4, 8, 12],
   [1, 16, 17, 4, 8, 12],
   [4, 8, 12],
   [1, 32, 33, 2, 8, 10],
   [2, 8, 10],
   [1, 16, 17],
   []]

def allLow := [1,2,3,4,5,6,7]

/-- Deleting the indicated one or two labels leaves a list that one of
the words maps into the given standard list. -/
def fill (words : List (List Nat)) (target : List Nat) (x y : Nat) :=
  words.any fun w =>
    w.all (fun v => v < 64) && allLow.all fun z =>
      z == x || z == y || target.contains (applyWord w z)

theorem toFive : allLow.all (fun x => allLow.all fun y =>
    x == y || fill words5 [1,2,3,4,5] x y) = true := by decide +kernel

theorem toSix : allLow.all (fun x => fill words6 [1,2,3,4,5,6] x x) = true :=
  by decide +kernel
end Klein.Witt
