import FiveSeedsMaps0
import FiveSeedsMaps1
import FiveSeedsMaps2
import FiveSeedsMaps3
namespace Klein.Five
open Seed Pf

def changes := block0 ++ block1 ++ block2 ++ block3
theorem checked : changes.all table5 = true := by
  simp only [changes,List.all_append,block0_ok,block1_ok,block2_ok,block3_ok,Bool.and_self]

/-- A local obstruction comes from the XOR of two incident labels being
one of the five distinguished labels. -/
def legal (x y : Nat) : Bool :=
  x != y && !(1 ≤ (x ^^^ y) && (x ^^^ y) ≤ 5 && cross x y)

def pool (p : Nat) := (List.range 8).map (fun a => 8*p+a)

def hit (goals : List (List Nat)) (xs : List Nat) :=
  changes.any fun m =>
    let ys := xs.map (act m)
    goals.any fun w => w.all (fun i => ys.contains i)

def test3 (p : Nat) :=
  (pool p).all fun x => (pool p).all fun y => (pool p).all fun z =>
    !(legal x y && legal x z && legal y z) || hit triples [x,y,z]
def test2 (p : Nat) :=
  (pool p).all fun x => (pool p).all fun y =>
    !legal x y || hit pairs [x,y]

set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

theorem changeBase :
    changes.all (fun m => (base5.map (act m)).isPerm base5) = true := by decide +kernel
theorem three : [1,2,3,4,5,6,7].all test3 = true := by decide +kernel
theorem two : test2 2 = true := by decide +kernel
end Klein.Five
