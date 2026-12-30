import MirrorComputeCore

/-! Three holomorphic rows of the mirror certificate. Coefficients of
z^m are stored in units of 10⁻²⁷ with m equal to 0, 4 or 2 modulo 8.
The Möbius pullback multiplies each component by its squared derivative. -/
namespace Bolza.Mirror.Q

def qa : List Int :=
  [94491118252306806803629134,
   1287942441842530335039425300,
   5851681315580995365925995700,
   8227606113838448915520923900,
   -2525372377508976843762924000,
   11644165284266006342632180000]
def qb : List Int :=
  [-922980959186139207292181160,
   4193502953285908397029224600,
   -3362277072978268004773764300,
   -841294261959021994165031310,
   -10962942440751068536526799000]
def qc : List Int :=
  [590638647428642630051606470,
   2683527636907840500593092900,
   -5020412512020625300586188700,
   -19636344887329812344567148000,
   16952794273868760860464714000]

def blockB (f : Nat → C) : Nat → List Int → C
  | _, [] => 0
  | m, a::t => C.ofI (I.rat a (10^27)) * f m + blockB f (m+8) t

def compB (f : Nat → C) (i : Nat) : C :=
  let a := blockB f 0 qa
  let b := blockB f 4 qb
  if i=0 then a+b else if i=1 then -C.imag*(a-b) else blockB f 2 qc

def jacB (j : Nat) : Vec C :=
  let v := invB j
  let u := mulB v v
  let t := mulB u u
  let d := 1 - pB*pB
  tab 56 fun k => C.ofI (d*d) * t.get k

def qB (j : Nat) : Vec (Vec C) :=
  let f := powersB j
  let u := jacB j
  tab 3 fun i => mulB (tab 56 fun k => compB (fun m => (f.get m).get k) i) u

def diffB (q : Vec (Vec C)) (i k : Nat) : C :=
  let a := (q.get i).get k
  let b := ((q.get (2-i)).get k).conj
  a - powC (-1) k * (if i=1 then -b else b)

def budgetB (j : Nat) : I :=
  let f := qB j
  let w := tab 56 (powI (radiusB j))
  total (fun i =>
    let s := total (fun k => (diffB f i k).bound * w.get k) 56
    s / I.ofInt 4 + I.rat 1 (10^18)) 3

def verify (j : Nat) : Bool := (budgetB j).le (I.rat 1 (10^11))

end Bolza.Mirror.Q
