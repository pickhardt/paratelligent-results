import Enumerate
namespace Klein.Six
open Pf Search

/-- Find k pairwise noncrossing, distinct labels. After choosing the
largest, recurse only on smaller compatible candidates. -/
def findSet : Nat → L → Bool
  | 0, _ => true
  | k+1, g => g.length > k && g.any fun x =>
      findSet k (g.filter fun y => y < x && !cross x y)

def safe (n : Nat) (cap : Bool) (g : L) (x : Nat) : Bool :=
  valid cap g x && !findSet n (g.filter fun y => !cross x y)

def room (cap : Bool) (g t : L) :=
  !cap || (List.range 7).all fun j =>
    ((g.filter fun y => y/8 == j+1).length +
     (t.filter fun y => y/8 == j+1).length ≥ 2 : Bool)

/-- true certifies absence of a completion. Running out of fuel never
certifies a branch. The pool is strictly shorter in both children. -/
def cut (n : Nat) (cap : Bool) : Nat → L → L → L → Bool
  | 0, _, _, _ => false
  | k+1, g, t, p =>
    if g.length = 19 then false else
    if g.length + t.length < 19 || !room cap g t then true else
    match t with
    | [] => true
    | x::xs =>
      cut n cap k g xs p &&
      match extend p (fresh x g) with
      | none => true
      | some q => cut n cap k (x::g) (xs.filter (safe n cap (x::g))) q

def close (n : Nat) (cap : Bool) (g : L) : Bool :=
  if findSet (n+1) g then true else
  match initial g with
  | none => true
  | some p =>
    cut n cap 65 g ((List.range 64).filter fun x =>
      8 ≤ x && !g.contains x && safe n cap g x) p
end Klein.Six
