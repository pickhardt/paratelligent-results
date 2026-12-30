import MirrorComputeCore
/-! Sparse evaluation of the bivariate mirror coefficients. For a radial
degree n, sum the angular terms first. The remaining multiplication by
the conjugate Taylor matrix then takes just 25 products per entry. -/
namespace Bolza.Mirror
abbrev BlockB := List (Nat × Vec I)
abbrev ChanB := Option Nat × BlockB
abbrev MatrixB := Vec (Vec C)

def phaseB (r : Option Nat) (m : Nat) : C :=
  match r with
  | none => 1
  | some q => if m%8 = q then -C.imag else C.imag

def factorB (r : Option Nat) (v : MatrixB) (n k : Nat) (a : Nat × Vec I) : C :=
  let t := C.ofI ((a.2.get n).half)
  t * phaseB r a.1 * (v.get (n+a.1)).get k

def stageB (v : MatrixB) (b : ChanB) : MatrixB :=
  tab 56 fun k => tab 25 fun n =>
    (b.2.map (factorB b.1 v n k)).foldr (· + ·) 0

def initialB (v : MatrixB) (b : ChanB) : MatrixB :=
  let f := stageB v b
  tab 56 fun k => tab 56 fun l =>
    total (fun n => (f.get k).get n * ((v.get n).get l).conj) 25

def hermitianB (f : MatrixB) (k l : Nat) : C :=
  (f.get k).get l + ((f.get l).get k).conj

def ctB : C := C.ofI (((I.rat 6 1).sqrt + (I.rat 2 1).sqrt).divNat 4)
def stB : C := C.ofI (((I.rat 6 1).sqrt - (I.rat 2 1).sqrt).divNat 4)
def thirdB : C := C.ofI ((I.rat 3 1).sqrt.half)
def halfB : C := C.ofI (I.rat 1 2)

def rotB (f : Nat → C) : Nat → C
  | 0 => -f 2
  | 1 => f 1
  | 2 => -f 0
  | 3 => ctB * f 3 + stB * f 5
  | 4 => stB * f 4 + ctB * f 6
  | 5 => stB * f 3 - ctB * f 5
  | 6 => ctB * f 4 - stB * f 6
  | 7 => -(halfB * f 7) + thirdB * f 8
  | _ => thirdB * f 7 + halfB * f 8

def diffB (v : Vec MatrixB) (i k l : Nat) : C :=
  let u := rotB (fun a => hermitianB (v.get a) l k) i
  hermitianB (v.get i) k l - (if (k+l)%2 = 0 then u else -u)

abbrev BudgetB := I × I

def termB (rs : Vec I) (v : Vec MatrixB) (i k l : Nat) : BudgetB :=
  let b := (diffB v i k l).bound
  (b * rs.get (k+l), I.ofInt (k+l) * b * rs.get (k+l-1))

def addB (p q : BudgetB) : BudgetB := (p.1 + q.1, p.2 + q.2)
def bothB (f : Nat → BudgetB) : Nat → BudgetB
  | 0 => (0,0)
  | n+1 => addB (bothB f n) (f n)

def channelsB (j : Nat) (bs : Vec ChanB) : Vec BudgetB :=
  let v := powersB j
  let rs := tab 112 (powI (radiusB j))
  let mat := tab 9 fun i => initialB v (bs.get i)
  tab 9 fun i => bothB (fun k => bothB (termB rs mat i k) 56) 56

def familyB (t : Vec BudgetB) (start len : Nat) : BudgetB :=
  bothB (fun q => t.get (start+q)) len

def capB (a b : Nat) (p : BudgetB) : Bool :=
  I.le p.1 (I.rat (a*1000000-4) (10^18)) &&
  I.le p.2 (I.rat (b*1000000-4) (10^18))

def checkDisk (bs : Vec ChanB) (j : Nat) : Bool :=
  let t := channelsB j bs
  capB 4 210 (familyB t 0 3) &&
  capB 10 600 (familyB t 3 4) &&
  capB 10 600 (familyB t 7 2)

def checkAll (bs : Vec ChanB) : Bool :=
  let p := Task.spawn fun _ => checkDisk bs 0
  let q := Task.spawn fun _ => checkDisk bs 1
  let r := Task.spawn fun _ => checkDisk bs 2
  checkDisk bs 3 && r.get && q.get && p.get

end Bolza.Mirror
