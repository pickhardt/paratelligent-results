import TreeIndices
/-! Executable subdivision checker. All interval and tree semantics are proved
in the accompanying Fix and Replay modules. -/

/-! Fix -/
namespace Klein.Fix

def unit : Int := 2^80

structure B where
  l : Int
  h : Int
  ok : Bool := true
  deriving Repr, Inhabited

namespace B

def ofInt (n : Int) : B := ⟨n * unit, n * unit, true⟩

instance : Zero B := ⟨ofInt 0⟩

instance : OfNat B 1 := ⟨ofInt 1⟩

instance : Add B := ⟨fun a b => ⟨a.l+b.l, a.h+b.h, a.ok && b.ok⟩⟩

instance : Neg B := ⟨fun a => ⟨-a.h, -a.l, a.ok⟩⟩

instance : Sub B := ⟨fun a b => ⟨a.l-b.h, a.h-b.l, a.ok && b.ok⟩⟩

def abs (a : B) : B :=
  ⟨max 0 (max a.l (-a.h)), max (-a.l) a.h, a.ok⟩

def roundOut (l h d : Int) (ok : Bool) : B :=
  ⟨l / d, -((-h) / d), ok⟩

def rat (n d : Int) : B := roundOut (n*unit) (n*unit) d (decide (0 < d))

def divNat (a : B) (n : Nat) : B := roundOut a.l a.h n (a.ok && decide (0 < n))

def half (a : B) : B := a.divNat 2

instance : Mul B := ⟨fun a b =>
  let ll := a.l * b.l
  let lh := a.l * b.h
  let hl := a.h * b.l
  let hh := a.h * b.h
  roundOut (min (min ll lh) (min hl hh)) (max (max ll lh) (max hl hh))
    unit (a.ok && b.ok)⟩

def lowerQuot (n : Int) (b : B) : Int :=
  n * unit / (if 0 ≤ n then b.h else b.l)

instance : Div B := ⟨fun a b =>
  ⟨lowerQuot a.l b, -lowerQuot (-a.h) b, a.ok && b.ok && decide (0 < b.l)⟩⟩

end B

end Klein.Fix

/-! FixSqrt -/
namespace Klein.Fix.B

def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else
    let seed := 1 <<< (n.log2 / 2 + 1)
    let r := Nat.repeat (fun x => (x + n / x) / 2) 9 seed
    if n < r*r then r-1 else r

def ceilSqrt (n : Nat) : Nat :=
  let r := isqrt n
  if r*r = n then r else r+1

def sqrt (a : B) : B :=
  let x := (a.l * unit).toNat
  let y := (a.h * unit).toNat
  let l := isqrt x
  let h := ceilSqrt y
  ⟨l, h, a.ok && decide (l*l ≤ x) && decide (y ≤ h*h)⟩

end Klein.Fix.B

/-! FixTrans -/
namespace Klein.Fix.B

def nested (a : B) : Nat → Nat → B
  | 0, _ => ofInt 1
  | n+1, k => ofInt 1 + (a * nested a n (k+1)).divNat (k+1)

def squarings (a : B) : Nat → B
  | 0 => a
  | n+1 => let b := squarings a n; b*b

def outOfRange : B := ⟨0,0,false⟩

def exp (a : B) : B :=
  if a.ok && decide (-32*unit ≤ a.l ∧ a.h ≤ 32*unit) then
    squarings (nested (a.divNat 512) 11 0 + ⟨-10,10,true⟩) 9
  else outOfRange

def sinh (a : B) := (a.exp - (-a).exp).half

def cosh (a : B) := (a.exp + (-a).exp).half

def propose (a : B) : Int :=
  let v := Float.ofInt a.l / Float.ofInt unit
  ((v.log * 1000000000000).toInt64).toInt

def byTrial (a : B) (n : Int) : B :=
  let s := rat n 1000000000000
  let u := s.exp
  let lower := s + 1 - u/a
  let upper := s + a/u - 1
  ⟨lower.l,upper.h,lower.ok && upper.ok⟩

def log (a : B) : B :=
  if a.ok && decide (0 < a.l) then byTrial a (propose a) else outOfRange

end Klein.Fix.B

/-! ReplayTree -/
namespace Klein.Play

open Klein.Box

abbrev Weights := List (Nat × Nat)

def pairs : Nat → List Nat → Option (Weights × List Nat)
  | 0, xs => some ([],xs)
  | n+1, i::w::xs => do
    let (l,ys) ← pairs n xs
    return ((i,w)::l,ys)
  | _+1,_ => none

def several : Nat → List Nat → Option (List Weights × List Nat)
  | 0,xs => some ([],xs)
  | _+1,[] => none
  | n+1,t::xs => do
    let (w,ys) ← pairs (t-13) xs
    let (l,zs) ← several n ys
    return (w::l,zs)

def group (t : Nat) (xs : List Nat) : Option (List Weights × List Nat) :=
  if t = 13 then
    match xs with
    | [] => none
    | k::ys => several k ys
  else several 1 (t::xs)

structure Machine (C : Type) where
  initial : C
  left : C → Fin 12 → C
  right : C → Fin 12 → C
  accept : C → Bool
  reject : C → List Weights → Bool

inductive Plan where
  | fork (axis : Fin 12) (l r : Plan)
  | accept
  | cut (w : List Weights)

def parse : Nat → List Nat → Option (Plan × List Nat)
  | 0,_ => none
  | _+1,[] => none
  | n+1,t::xs =>
    if e : t < 12 then do
      let (l,ys) ← parse n xs
      let (r,zs) ← parse n ys
      return (.fork ⟨t,e⟩ l r, zs)
    else if t = 12 then some (.accept,xs)
    else do
      let (rows,rest) ← group t xs
      return (.cut rows,rest)

namespace Machine
variable {C : Type} (z : Machine C)

/-- Forking a pure computation preserves its result by definition. -/
@[noinline] def both (par : Bool) (l r : Unit → Bool) : Bool :=
  if par then
    let job := Task.spawn l
    r () && job.get
  else r () && l ()

def runPlan (u : C) (depth : Nat) : Plan → Bool
  | .fork i l r =>
    both (decide (depth < 14))
      (fun _ => runPlan (z.left u i) (depth+1) l)
      (fun _ => runPlan (z.right u i) (depth+1) r)
  | .accept => z.accept u
  | .cut rows => z.reject u rows

def check (xs : List Nat) : Bool :=
  match parse 128 xs with
  | some (p, []) => z.runPlan z.initial 0 p
  | _ => false

end Machine


end Klein.Play

/-! ReplayCell -/
namespace Klein.Play

open Klein.Box

open Klein.Fix

abbrev V := Fin 12 → B

structure Entries where
  read : V

@[noinline] def entries (f : V) : Entries :=
  let data := Array.ofFn f
  ⟨fun i => data[i.val]'(by simp only [data, Array.size_ofFn]; exact i.isLt)⟩

@[macro_inline] def cache (f : V) : V :=
  (entries f).read

structure Region where
  lo : V
  hi : V

namespace Region

@[macro_inline] def center (c : Region) : V := cache fun i => (c.lo i + c.hi i).half

@[macro_inline] def radius (c : Region) : V := cache fun i => (c.hi i - c.lo i).half

def midpoint (c : Region) (i : Fin 12) : B := (c.lo i + c.hi i).half

def write (v : V) (i : Fin 12) (b : B) : V := fun j => if j=i then b else v j

def left (c : Region) (i : Fin 12) : Region :=
  ⟨cache c.lo, cache (write c.hi i (c.midpoint i))⟩

def right (c : Region) (i : Fin 12) : Region :=
  ⟨cache (write c.lo i (c.midpoint i)), cache c.hi⟩

@[macro_inline] def refPoint : V := cache fun i =>
  if i.val < 6 then B.rat (4*8862963027921551) 18014398509481984
  else B.rat 8862963027921551 18014398509481984

def start : Region :=
  ⟨cache fun i => refPoint i - if i.val < 6 then B.rat 332 100000 else B.ofInt 6,
   cache fun i => refPoint i + if i.val < 6 then B.rat 128 1000 else B.ofInt 6⟩

def leCheck (a b : B) : Bool := a.ok && b.ok && decide (a.h ≤ b.l)

def tolerance (i : Fin 12) : B :=
  if i.val < 6 then B.rat 299 10000 else B.rat 499 10000

@[macro_inline] def targetLo : V := cache fun i => refPoint i - tolerance i

@[macro_inline] def targetHi : V := cache fun i => refPoint i + tolerance i

def accept (c : Region) : Bool := (List.finRange 12).all fun i =>
  leCheck (targetLo i) (c.lo i) && leCheck (c.hi i) (targetHi i)

def guard (c : Region) : Bool := (List.finRange 12).all fun i =>
  if i.val < 6 then leCheck (B.rat 196465 100000) (c.lo i) && leCheck 0 (c.hi i)
  else true

end Region

end Klein.Play

/-! ReplayMath -/
namespace Klein.Play

open Klein.Box Klein.Fix

structure Tab (α : Type) where
  v : Array α
  otherwise : Nat → α

@[noinline] def tab {α : Type} (n : Nat) (f : Nat → α) : Tab α :=
  ⟨Array.ofFn (fun i : Fin n => f i),f⟩

def Tab.get {α : Type} (t : Tab α) (i : Nat) : α :=
  if e : i < t.v.size then t.v[i] else t.otherwise i

def totalB (f : Nat → B) : Nat → B
  | 0 => 0
  | n+1 => totalB f n + f n

def supportB (v r : Fin 12 → B) : B :=
  ((List.finRange 12).map fun i => (v i).abs * r i).foldr (· + ·) 0

def crossB (_i m j : Nat) := if m.testBit j then (1:B) else -1

def shiftB (i j : Nat) : B := if i < 12 then (if j=i%3 then 1 else -1) else 0

def deltaB (i m j : Nat) (k : Fin 12) : B :=
  let a := (crossB i m j).half
  (if k=Tetra.twist (Tetra.edge i j) then a else 0) +
  (if k=Tetra.cuff (Tetra.edge i j) then a*shiftB i j else 0)

end Klein.Play

/-! ReplayLink -/
namespace Klein.Fix.B

def hyper (a : B) : B × B :=
  let p := a.exp
  let q := (1:B)/p
  ((p+q).half,(p-q).half)

end Klein.Fix.B

namespace Klein.Play

open Klein.Box Klein.Fix

structure L where
  factor : B
  grad : Fin 12 → B
  err : B

def entry (i : Fin 12) (v : B) (j : Fin 12) := if j=i then v else 0

def seamWith (v : Fin 12 → B × B) (r : Fin 12 → B) (i j k : Fin 12) (s : B) : L :=
  let (ci,si) := v i
  let (cj,sj) := v j
  let (ck,sk) := v k
  let ch := ci*cj+ck
  let sh := si*sj
  let f := ((ch/sh + s).half).sqrt
  let den := ch + s*sh
  let u := ((si*cj + s*(ci*sj))/den).half
  let gi := u - (ci/si).half
  let gj := s*u - (cj/sj).half
  let gk := (sk/den).half
  let rad := r i+r j+r k
  let e := (rad*rad).divNat 8 + B.rat 211 10000 * (r i*r i + r j*r j)
  ⟨f,fun l => entry i gi l + entry j gj l + entry k gk l,e⟩

def seam (x r : Fin 12 → B) (i j k : Fin 12) (s : B) : L :=
  seamWith (fun u => (x u).hyper) r i j k s

end Klein.Play

/-! ReplayStates -/
namespace Klein.Play

open Klein.Box

open Klein.Fix Tetra

abbrev Hyp := Fin 12 → B × B

@[macro_inline] def hyp (x : V) : Hyp :=
  let s := tab 6 (fun k => (x (cuff k)).hyper)
  fun i => if i.val < 6 then s.get i.val else (x i).hyper

def links (v : Hyp) (r : V) (i : Nat) : Tab (L × L) :=
  tab (count i) fun j =>
    let a := cuff (edge i j)
    let b := cuff (edge i (j+1))
    let c := cuff (other (edge i j) (edge i (j+1)))
    (seamWith v r a b c 1, seamWith v r a b c (-1))

def pick (t : Tab (L × L)) (i m j : Nat) : L :=
  if m.testBit j = m.testBit ((j+1)%count i) then (t.get j).1 else (t.get j).2

def off (x : V) (i m j : Nat) :=
  (crossB i m j).half * (x (twist (edge i j)) + shiftB i j * x (cuff (edge i j)))

structure State where
  z : B
  v : V
  rem : B

def stateB (x : V) (t : Tab (L × L)) (i m : Nat) : State :=
  let js := List.range (count i)
  let l := js.map (pick t i m)
  let u := (js.map (off x i m)).foldr (· + ·) 0
  let w := (l.map L.factor).foldr (· * ·) 1
  let err := (l.map L.err).foldr (· + ·) 0
  let v := cache fun k =>
    (js.map (fun j => deltaB i m j k)).foldr (· + ·) 0 +
    (l.map (fun g => g.grad k)).foldr (· + ·) 0
  ⟨u.exp.half * w, v, err⟩

end Klein.Play

/-! ReplayRows -/
namespace Klein.Play

open Klein.Box

open Klein.Fix Tetra

abbrev Pair := V × B

@[macro_inline] def summed (n : Nat) (f : Nat → B) (v : Nat → V) : V :=
  cache fun k => totalB (fun j => f j * v j k) n

def lowerTerm (r : V) (s : State) : B × B :=
  let e := s.z*s.rem.exp
  let d := supportB s.v r
  let cs := d.hyper
  (-(e*(cs.2/d)),e*cs.1)

def upperB (n : Nat) (t : Tab State) : Pair :=
  let z := fun j => (t.get j).z
  let a := totalB z n
  (summed n z (fun j => (t.get j).v),
    a * (((B.rat 2095001 1000000).cosh / a).log))

def lowerB (n : Nat) (t : Tab State) (r : V) : Pair :=
  let coeff := tab n fun j => lowerTerm r (t.get j)
  (summed n (fun j => (coeff.get j).1) (fun j => (t.get j).v),
    totalB (fun j => (coeff.get j).2) n - (B.rat 1964659 1000000).cosh)

def circuit (x r : V) (v : Hyp) (id : Nat) : Pair :=
  let i := (id/2)%15
  let n := 2^count i
  let a := links v r i
  let t := tab n (stateB x a i)
  if id%2=0 then upperB n t else lowerB n t r

end Klein.Play

/-! ReplayDual -/
namespace Klein.Play

open Klein.Box

open Klein.Fix

structure RB where
  a : V
  b : B

def rowAt (ws : Weights) (j : Nat) : Nat × Nat := ws[j]?.getD (0,0)

def legal (m : Nat) (ws : Weights) : Bool :=
  ws.all fun p => decide (p.1 < 30 ∧ (p.1 % 2 = 1 ∨ (p.1 ≠ 0 ∧ p.1 ≠ 2*m)))

def weighted (get : Nat → RB) (ws : Weights) (j : Nat) : B × RB :=
  let p := rowAt ws j
  (B.ofInt p.2, get p.1)

def bound (r : V) (get : Nat → RB) (ws : Weights) : B :=
  let t := tab ws.length (weighted get ws)
  totalB (fun j => (t.get j).1 * (t.get j).2.b) ws.length +
  supportB (fun k => totalB (fun j => (t.get j).1 * (t.get j).2.a k) ws.length) r

def negative (v : B) : Bool := v.ok && decide (v.h < 0)

def checkCuts (r : V) (get : Nat → RB) (cs : List Weights) : Bool :=
  cs.all (fun ws => ws.all (fun p => decide (p.1 < 30)) && negative (bound r get ws)) &&
  Tetra.representatives.all (fun m => cs.any (legal m))

end Klein.Play

namespace Klein.Play
def reject (c : Region) (cs : List Weights) : Bool :=
  let x := c.center
  let r := c.radius
  let v := hyp x
  c.guard && checkCuts r (fun i => let p := circuit x r v i; ⟨p.1,p.2⟩) cs

def verifier : Machine Region := ⟨Region.start,Region.left,Region.right,Region.accept,reject⟩

def replayText (s : String) : Bool :=
  match (s.trim.split (fun c => c == ' ' || c == '\n')).mapM String.toNat? with
  | none => false
  | some tokens => verifier.check tokens
end Klein.Play
