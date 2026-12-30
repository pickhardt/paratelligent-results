import Pfaffian
namespace Klein.Search
open Pf
abbrev L := List Nat
def rowD (i j c d : Nat) :=
  (oriented c i ^^^ oriented c j) ^^^ (oriented d i ^^^ oriented d j)

/-- Only diamonds incident to v are new. The two lists treat v as an
endpoint of the shared edge and as a common neighbour respectively. -/
def fresh (v : Nat) (g : L) : L :=
  let a := g.filter (cross v)
  let b := g.filter (fun x => !cross v x)
  (a.flatMap fun j =>
    let t := a.filter (fun x => cross x v && cross x j)
    t.flatMap fun c => (t.filter fun d => d < c && !cross c d).map (rowD v j c)) ++
  (a.flatMap fun i =>
    (a.filter fun j => j < i && cross i j).flatMap fun j =>
      (b.filter fun d => cross d i && cross d j).map (rowD i j v))

/-- A row equal to 1 expresses the impossible constant equation. -/
def insertRow (x : Nat) (p : L) : Option L :=
  if x = 0 then some p else if x = 1 then none else
  match p with
  | [] => some [x]
  | y::ys =>
    let z := x ^^^ y
    if z < x && z < y then (insertRow z ys).map (y :: ·)
    else if x > y then some (x::y::ys)
    else (insertRow x ys).map (y :: ·)

def extend (p : L) : L → Option L
  | [] => some p
  | r::rs => (insertRow r p).bind fun q => extend q rs

def initial : L → Option L
  | [] => some []
  | x::xs => (initial xs).bind fun q => extend q (fresh x xs)

def valid (cap : Bool) (g : L) (x : Nat) : Bool :=
  (!cap || (g.filter fun y => y/8 == x/8).length < 2) &&
  g.all fun y => !(cross x y && g.contains (x ^^^ y))

def tree (cap : Bool) : Nat → L → L → L → List L
  | 0, _, _, _ => []
  | fuel+1, g, t, p =>
    if g.length = 19 then [g] else if g.length + t.length < 19 then [] else
    match t with
    | [] => []
    | x::xs =>
      let rest := tree cap fuel g xs p
      match extend p (fresh x g) with
      | none => rest
      | some q => tree cap fuel (x::g) (xs.filter (valid cap (x::g))) q ++ rest

def run (cap : Bool) (g : L) :=
  match initial g with
  | none => []
  | some p =>
    tree cap 65 g ((List.range 64).filter fun x =>
      8 ≤ x && !g.contains x && valid cap g x) p

def g1 : L := [1,2,3,4,5,6,8,10,12]
def g2 : L := [1,2,3,4,5,6,24,27,28]
def g3 : L := [1,2,3,4,5,6,24,27]
def g4 : L := [1,2,3,4,5,6,24,31]
end Klein.Search
