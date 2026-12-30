import ColumnData
namespace Klein.Column

def k (m n : Nat) : Int := (n:Int)*(m+n)

structure State where
  curr : Int
  prev : Int
  den : Int
  ok : Bool

def limit (a d : Int) := decide (max a (-a) ≤ 100*d)

def state (m : Nat) : Nat → State
  | 0 => ⟨1,0,1,limit 1 1⟩
  | n+1 =>
    let p := state m n
    let u := k m (n+1) * D
    let v := (2*k m n * D-L)*p.curr - k m (n-1)*D*p.prev
    ⟨v,u*p.curr,u*p.den,p.ok && limit v (u*p.den)⟩

def amp (i : Nat) : Int × Int := amplitudes[i]?.getD (0,0)
def rad (i : Nat) : Int := radii[i]?.getD 0
def freq (i : Nat) : Nat := (modes[i]?.getD (0,false)).1
def valid (i : Nat) : Bool :=
  let (a,b) := amp i
  let q := rad i
  decide (a*a+b*b ≤ q*q ∧ 0 ≤ q ∧ q ≤ 20*D ∧ freq i ≤ 68) && (state (freq i) 51).ok

def checkData : Bool :=
  decide (modes.length = 79 ∧ amplitudes.length = 79 ∧ radii.length = 79) &&
  (List.range 79).all valid
end Klein.Column
