import ColumnEdges

/-! Projective transformations over F₇, represented with first nonzero
entry one. The matrices act by monomial conjugation. Both transport
sums and both choices of the class sign are evaluated from these maps. -/
namespace Klein.Column
open Ball

structure G where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr, Inhabited

def G.det (g : G) := (g.a*g.d + 49 - g.c*g.b)%7
def G.sign (g : G) : Bool := [1,2,4].contains g.det
def inv (a : Nat) := [0,1,4,5,2,3,6][a%7]?.getD 0

def group : List G :=
  let l := List.range 7
  let t := l.flatMap fun b => l.flatMap fun c => l.map fun d => G.mk 1 b c d
  let s := l.flatMap fun c => l.map fun d => G.mk 0 1 c d
  (t++s).filter (fun g => g.det != 0)

def G.times (x y : G) : G :=
  let a := (x.a*y.a+x.b*y.c)%7
  let b := (x.a*y.b+x.b*y.d)%7
  let c := (x.c*y.a+x.d*y.c)%7
  let d := (x.c*y.b+x.d*y.d)%7
  let u := inv (if a=0 then b else a)
  ⟨a*u%7,b*u%7,c*u%7,d*u%7⟩

def G.perm (g : G) (i : Nat) : Nat × Nat :=
  let u := if i=7 then g.a else (g.a*i+g.b)%7
  let v := if i=7 then g.c else (g.c*i+g.d)%7
  let w := if v=0 then u else v
  let b := w*w*inv g.det%7
  (if v=0 then 7 else u*inv v%7, [0,0,2,1,1,2,0][b]?.getD 0)

def side : Nat → G
  | 0 => ⟨1,6,0,6⟩
  | 1 => ⟨1,0,0,6⟩
  | _ => ⟨0,1,1,0⟩

def transporters (n : Nat) :=
  group.filter fun g => g.times (side n) == (side 1).times g

def class8 :=
  group.filter fun g => (g.a+g.d)^2%7 == (6*g.det)%7

def transport (g : G) (m : Mat) : Mat := Id.run do
  let mut out : Mat := Array.replicate 64 0
  for i in [:8] do
    let (k,e) := g.perm i
    for j in [:8] do
      let (l,f) := g.perm j
      out := out.set! (8*k+l) ((param 5).pow ((e+3-f)%3) * mat m i j)
  return out

def transportSum (l : List G) (signed : Bool) (m : Mat) : Mat :=
  l.foldl (fun a g =>
    let b := transport g m
    if signed && !g.sign then subP a b else addP a b) (Array.replicate 64 0)

def jump (fields : Array Field) (normal : Bool) (i : Nat) : P :=
  let f := fun j => let x := fields[j]?.getD default; if normal then x.u else x.f
  let (k,v) := (side 2).perm i
  let b := scale ((param 5).pow v) (f i)
  if normal then addP (f k) b else subP (f k) b

structure Evidence where
  fields : Array Field
  plus : Mat
  minus : Mat

def compute : Evidence :=
  let e0 := edge 0
  let e1 := edge 1
  let e2 := edge 2
  let a := Task.spawn fun _ => integralMatrix e0 (edgeFields e0)
  let b := Task.spawn fun _ => integralMatrix e1 (edgeFields e1)
  let z := edgeFields e2
  let m := integralMatrix e2 z
  let t := addP (addP (transportSum (transporters 0) true a.get)
    (transportSum (transporters 1) true b.get)) (transportSum (transporters 2) true m)
  let j := scale (param 9) (transportSum class8 false t)
  ⟨z,addP t j,subP t j⟩

def Evidence.output (a : Evidence) (b : Bool) (i j : Nat) :=
  mat (if b then a.plus else a.minus) i j
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n
def weight (a : Raw) := a.size + a.e
def normLower (a : Raw) :=
  (max 0 ((a.r.natAbs:Int)-a.e))^2 + (max 0 ((a.i.natAbs:Int)-a.e))^2

def Evidence.jumpSum (a : Evidence) (normal : Bool) (i : Nat) :=
  let p := jump a.fields normal i
  total (fun k => weight (polyCoeff p k).raw) depth

def Evidence.normSq (a : Evidence) (b : Bool) :=
  total (fun i => total (fun j => normLower (a.output b i j).raw) 8) 8

def Evidence.check (a : Evidence) : Bool :=
  [false,true].all fun b =>
    ((List.range 8).all fun i => decide (a.jumpSum b i * 10^30 ≤ 2*D)) &&
      decide ((280*D)^2 < a.normSq b)

end Klein.Column
