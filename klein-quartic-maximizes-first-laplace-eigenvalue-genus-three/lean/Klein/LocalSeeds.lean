import Maps
namespace Klein.Seed
open Klein.Pf
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def legal (x y : Nat) : Bool :=
  x != y && !(1 ≤ (x ^^^ y) && (x ^^^ y) ≤ 6 && cross x y)
def triple (s : List Nat) : Bool :=
  (s.contains 8 && s.contains 10 && s.contains 12) ||
  (s.contains 24 && s.contains 27 && s.contains 28)
def pair (s : List Nat) : Bool :=
  s.contains 24 && (s.contains 27 || s.contains 31)
def pool (p : Nat) := (List.range 8).map (fun a => 8*p+a)
def hit (goal : List Nat → Bool) (xs : List Nat) :=
  maps.any fun m => goal (xs.map (act m))
def test3 (p : Nat) :=
  (pool p).all fun x => (pool p).all fun y => (pool p).all fun z =>
    !(legal x y && legal x z && legal y z) || hit triple [x,y,z]
def test2 (p : Nat) :=
  (pool p).all fun x => (pool p).all fun y =>
    !legal x y || hit pair [x,y]

theorem three : [1,2,3,4,5,6,7].all test3 = true := by decide +kernel
theorem two : [3,5,6].all test2 = true := by decide +kernel
end Klein.Seed
