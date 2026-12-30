import Classification
namespace Klein.Mark
open Pf
abbrev L := List Nat

def remaining (g c q : L) :=
  g.filter fun t => !c.contains t && !q.contains t

/-- The quadrilateral w crosses two edges i,j on the triangle t. The
Pfaffian mask compares the products of the two oriented signs. -/
def parity (t w i j : Nat) :=
  (oriented t i ^^^ oriented w i) ^^^ (oriented t j ^^^ oriented w j)

def pathTest (rs : L) (ids : Nat → Nat → L) (q : L) (t i j k : Nat) :=
  q.any fun w => cross w i && cross w j && !cross w k &&
    parity t w i j == combine rs (ids t w)

def rowTest (rs : L) (ids : Nat → Nat → L) (c q : L) (t : Nat) :=
  match support c t with
  | [i,j,k] =>
    pathTest rs ids q t i j k && pathTest rs ids q t j k i && pathTest rs ids q t k i j
  | _ => false

def check (g c q : L) (ts : List L) (ids : Nat → Nat → L) : Bool :=
  c.all g.contains && q.all g.contains &&
  c.all (fun i => q.any fun w => cross w i) &&
  ts.all (good g) && (remaining g c q).all (rowTest (ts.map row) ids c q)

set_option maxRecDepth 65536
set_option maxHeartbeats 0
def c0 : List Nat := [12, 20, 35, 47, 55, 59]
def q0 : List Nat := [27, 28, 31]
def ids0 : Nat → Nat → List Nat
  | 14, 27 => [4]
  | 14, 28 => [22, 23, 32, 33]
  | 14, 31 => [46]
  | 21, 27 => [3]
  | 21, 28 => [0, 5, 13, 17, 18, 22, 23, 32, 33]
  | 21, 31 => [0, 5, 10, 18, 46]
  | 33, 27 => [4, 22]
  | 33, 28 => [32, 33]
  | 33, 31 => [23, 46]
  | 34, 27 => [3, 35]
  | 34, 28 => [0, 5, 13, 17, 18, 22, 23, 32, 33, 35, 36]
  | 34, 31 => [0, 5, 10, 18, 36, 46]
  | 42, 31 => [11, 13, 34, 35, 37]
  | 42, 28 => [34, 38]
  | 42, 27 => [0, 4, 13, 17, 18, 35, 37, 38]
  | 45, 27 => [4, 22, 27]
  | 45, 28 => [27, 28, 32, 33]
  | 45, 31 => [23, 28, 46]
  | 49, 31 => [10, 11, 17, 21, 22, 32]
  | 49, 28 => [21, 30]
  | 49, 27 => [0, 3, 13, 17, 18, 22, 30, 32]
  | 54, 27 => [3, 35, 39]
  | 54, 28 => [0, 5, 13, 17, 18, 22, 23, 32, 33, 35, 36, 39, 41]
  | 54, 31 => [0, 5, 10, 18, 36, 41, 46]
  | 61, 31 => [10, 11, 14, 18, 24]
  | 61, 28 => [24, 31]
  | 61, 27 => [0, 3, 13, 14, 31]
  | 62, 31 => [11, 25]
  | 62, 28 => [10, 15, 18, 25, 43]
  | 62, 27 => [0, 4, 10, 15, 17, 43]
  | _, _ => []
theorem check0 : check C0.g c0 q0 C0.ts ids0 = true := by decide +kernel
def c1 : List Nat := [14, 17, 31, 33, 47, 62]
def q1 : List Nat := [49, 54, 55]
def ids1 : Nat → Nat → List Nat
  | 12, 54 => [14]
  | 12, 49 => [13, 38]
  | 12, 55 => [47]
  | 21, 54 => [35]
  | 21, 49 => [29, 30, 34, 38]
  | 21, 55 => [15, 29, 30, 36, 47]
  | 27, 54 => [1, 35]
  | 27, 49 => [1, 2, 29, 30, 34, 38]
  | 27, 55 => [2, 15, 29, 30, 36, 47]
  | 28, 55 => [15]
  | 28, 54 => [29, 30, 35, 39]
  | 28, 49 => [34]
  | 34, 55 => [9, 15]
  | 34, 54 => [9, 20, 29, 30, 35, 39]
  | 34, 49 => [20, 34]
  | 35, 54 => [10, 14]
  | 35, 49 => [10, 13, 27, 38]
  | 35, 55 => [27, 47]
  | 42, 49 => [11, 13]
  | 42, 54 => [11, 14, 30, 39]
  | 42, 55 => [29, 36]
  | 45, 54 => [12, 14]
  | 45, 49 => [12, 13, 33, 38]
  | 45, 55 => [33, 47]
  | 59, 49 => [13, 16]
  | 59, 54 => [14, 16, 24, 25, 29, 30, 36, 39]
  | 59, 55 => [24, 25]
  | 61, 55 => [15, 17]
  | 61, 54 => [17, 29, 30, 35, 37, 39]
  | 61, 49 => [34, 37]
  | _, _ => []
theorem check1 : check C1.g c1 q1 C1.ts ids1 = true := by decide +kernel
def c2 : List Nat := [14, 17, 31, 33, 47, 62]
def q2 : List Nat := [49, 54, 55]
def ids2 : Nat → Nat → List Nat
  | 20, 49 => [13]
  | 20, 54 => [9, 14, 19]
  | 20, 55 => [48]
  | 21, 54 => [18, 19, 30, 35]
  | 21, 49 => [25, 27]
  | 21, 55 => [9, 15, 18, 30, 36, 40, 48]
  | 27, 54 => [2, 18, 19, 30, 35]
  | 27, 49 => [2, 5, 25, 27]
  | 27, 55 => [5, 9, 15, 18, 30, 36, 40, 48]
  | 28, 55 => [15]
  | 28, 54 => [9, 18, 21, 30, 35]
  | 28, 49 => [21, 25]
  | 34, 55 => [9, 15]
  | 34, 54 => [35]
  | 34, 49 => [18, 25, 30]
  | 35, 54 => [10, 14]
  | 35, 49 => [10, 13, 22, 27]
  | 35, 55 => [9, 18, 22, 30, 36, 40]
  | 42, 49 => [11, 13]
  | 42, 54 => [9, 11, 14, 19, 23]
  | 42, 55 => [23, 48]
  | 45, 54 => [12, 14]
  | 45, 49 => [12, 13, 24, 27]
  | 45, 55 => [9, 18, 24, 30, 36, 40]
  | 59, 49 => [13, 16]
  | 59, 54 => [9, 14, 16, 19, 26]
  | 59, 55 => [26, 48]
  | 61, 55 => [15, 17]
  | 61, 54 => [9, 18, 21, 30, 35, 46]
  | 61, 49 => [17, 21, 25, 46]
  | _, _ => []
theorem check2 : check C2.g c2 q2 C2.ts ids2 = true := by decide +kernel
end Klein.Mark
