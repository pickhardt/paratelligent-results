import TreeCore
import ColumnRadialCore

/-!
The trial column has signed angular frequencies k from -68 to 68. Its
two orthogonal types are the seven finite coordinates and infinity.
After summing over the seven finite coordinates only pairs of frequencies
congruent modulo seven remain, with multiplicity seven.  The amplitude
at frequency zero occurs twice. The 51 radial coefficients gain one
extra slot on multiplication by the conformal factor.
-/
namespace Klein.KDensity
open Klein.Fix Klein.Play Klein.Column

/-- Shifted index i corresponds to signed frequency i - 68. -/
def freqZ (i : Nat) : Int := (i:Int) - 68
def mdeg (i : Nat) := (freqZ i).natAbs
def firstMode (n : Nat) := n + (n+6)/7
def atom (i : Nat) (infty imag : Bool) : Int :=
  let n := mdeg i
  let p := amp (firstMode n + if infty then 1 else 0)
  if infty && n%7 != 0 then 0 else
  (if n=0 then 2 else 1) * (if imag then p.2 else p.1)

def moment (i j : Nat) (imag : Bool) : Int :=
  let pair := fun b =>
    if imag then atom i b false * atom j b true - atom i b true * atom j b false
    else atom i b false * atom j b false + atom i b true * atom j b true
  7 * pair false + pair true

/-- Multipliers e = 0, +1 and -1 select the column and the two polar
combinations of its derivatives, respectively. -/
def mult (e : Int) (i a : Nat) : Int :=
  if e=0 then 1 else ((mdeg i + 2*a : Nat):Int) + e * freqZ i

def radialB (n a : Nat) : B :=
  let s := state n a
  if a < 51 then B.rat s.curr s.den else 0

def localB (e : Int) (i a : Nat) : B :=
  let main := B.ofInt (mult e i a) * radialB (mdeg i) a
  if e=0 ∨ a=0 then main
  else main - B.ofInt (mult e i (a-1)) * radialB (mdeg i) (a-1)

def radialData (e : Int) : Tab (Tab B) := tab 137 fun i => tab 52 (localB e i)

def convolutionB (x y : Tab B) (s : Nat) : B :=
  totalB (fun a =>
    if a ≤ s ∧ s-a < 52 then x.get a * y.get (s-a) else 0) 52

def shift (i j : Nat) := (mdeg i + mdeg j) / 2
def count (d : Nat) := 137 - 7*d

/-- p is the half-degree before subtracting the derivative offset.
The parity of the total degree is the parity of d. -/
def degree (e : Int) (d p : Nat) := 2*p + d%2 - if e=0 then 0 else 2
def offset (e : Int) (d p : Nat) : Int :=
  if e=0 ∧ d=0 ∧ p=0 then 56 else 0
def copies (d : Nat) : Int := if d=0 then 1 else 2

def crossB (d i : Nat) := (B.rat (moment i (i+7*d) false) (D*D),
                            B.rat (moment i (i+7*d) true) (D*D))

def coeffsB (v : Tab (Tab B)) (d p i : Nat) : B :=
  let j := i+7*d
  let b := shift i j
  if b ≤ p ∧ p-b ≤ 102 then convolutionB (v.get i) (v.get j) (p-b)
  else 0

def coeffNormB (z : Tab (B × B)) (t : Tab B) (e : Int) (d p : Nat) : B :=
  let a := totalB (fun i => (z.get i).1 * t.get i) (count d) - B.ofInt (offset e d p)
  let b := totalB (fun i => (z.get i).2 * t.get i) (count d)
  (a*a+b*b).sqrt

def powerB : Nat → B
  | 0 => 1
  | n+1 => B.rat 301 1000 * powerB n

/-- At degree 70 and above the crude coefficient bound is sufficient. -/
def tiny : B := ⟨0,100000000000,true⟩

def small (b : B) : Bool :=
  b.ok && decide (-100000*unit ≤ b.l ∧ b.h ≤ 100000*unit)

def smallData (v : Tab (Tab B)) (z : Tab (Tab (B × B))) : Bool :=
  (List.range 137).all (fun i => (List.range 52).all (fun a => small ((v.get i).get a))) &&
  (List.range 20).all (fun d => (List.range (count d)).all (fun i =>
    small (((z.get d).get i).1) && small (((z.get d).get i).2)))

def table := tab 20 (fun d => tab (count d) (crossB d))
def harmonicsB (v : Tab (Tab B)) (e : Int) (d : Nat) : B :=
  let z := table.get d
  let f := fun p =>
    if p < 36 then
      let c := tab (count d) (coeffsB v d p)
      coeffNormB z c e d p * powerB (degree e d p)
    else tiny
  B.ofInt (copies d) * totalB f 171

def envelopeB (e : Int) : B :=
  let v := radialData e
  if smallData v table then totalB (harmonicsB v e) 20 else ⟨0,0,false⟩

def passes (e cap : Int) : Bool :=
  let b := envelopeB e
  b.ok && decide (1000*b.h ≤ cap*unit)

end Klein.KDensity
