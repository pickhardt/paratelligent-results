import Std

/-! Arithmetic for the mirror checks on the absolute grid 10⁻⁶⁰. -/
namespace Bolza.Mirror

def unit : Int := 10^60

structure I where
  l : Int
  h : Int
  ok : Bool := true
  deriving Repr, Inhabited

namespace I

def ofInt (n : Int) : I := ⟨n * unit, n * unit, true⟩

instance : Zero I := ⟨ofInt 0⟩

instance : OfNat I 1 := ⟨ofInt 1⟩

instance : Add I := ⟨fun a b => ⟨a.l+b.l, a.h+b.h, a.ok && b.ok⟩⟩

instance : Neg I := ⟨fun a => ⟨-a.h, -a.l, a.ok⟩⟩

instance : Sub I := ⟨fun a b => ⟨a.l-b.h, a.h-b.l, a.ok && b.ok⟩⟩

def abs (a : I) : I :=
  ⟨max 0 (max a.l (-a.h)), max (-a.l) a.h, a.ok⟩

def roundOut (l h d : Int) (ok : Bool) : I :=
  ⟨l / d, -((-h) / d), ok⟩

def rat (n : Int) (d : Nat) : I := roundOut (n*unit) (n*unit) d (decide (0 < d))

def divNat (a : I) (n : Nat) : I := roundOut a.l a.h n (a.ok && decide (0 < n))

def half (a : I) : I := a.divNat 2

instance : Mul I := ⟨fun a b =>
  let ll := a.l * b.l
  let lh := a.l * b.h
  let hl := a.h * b.l
  let hh := a.h * b.h
  roundOut (min (min ll lh) (min hl hh)) (max (max ll lh) (max hl hh))
    unit (a.ok && b.ok)⟩

def lowerQuot (n : Int) (b : I) : Int :=
  n * unit / (if 0 ≤ n then b.h else b.l)

instance : Div I := ⟨fun a b =>
  ⟨lowerQuot a.l b, -lowerQuot (-a.h) b, a.ok && b.ok && decide (0 < b.l)⟩⟩

end I

end Bolza.Mirror

/-! FixSqrt -/
namespace Bolza.Mirror.I

def isqrt (n : Nat) : Nat :=
  if n = 0 then 0 else
    let seed := 1 <<< (n.log2 / 2 + 1)
    let r := Nat.repeat (fun x => (x + n / x) / 2) 11 seed
    if n < r*r then r-1 else r

def ceilSqrt (n : Nat) : Nat :=
  let r := isqrt n
  if r*r = n then r else r+1

def sqrt (a : I) : I :=
  let x := (a.l * unit).toNat
  let y := (a.h * unit).toNat
  let l := isqrt x
  let h := ceilSqrt y
  ⟨l, h, a.ok && decide (l*l ≤ x) && decide (y ≤ h*h)⟩

end Bolza.Mirror.I


namespace Bolza.Mirror

def I.inv (a : I) := 1/a

def I.le (a b : I) : Bool := a.ok && b.ok && decide (a.h ≤ b.l)

structure C where
  re : I
  im : I
  deriving Repr, Inhabited

namespace C

def ofI (a : I) : C := ⟨a,0⟩
def imag : C := ⟨0,1⟩
instance : Zero C := ⟨ofI 0⟩
instance : OfNat C 1 := ⟨ofI 1⟩
instance : Add C := ⟨fun a b => ⟨a.re+b.re,a.im+b.im⟩⟩
instance : Neg C := ⟨fun a => ⟨-a.re,-a.im⟩⟩
instance : Sub C := ⟨fun a b => ⟨a.re-b.re,a.im-b.im⟩⟩
instance : Mul C := ⟨fun a b => ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩⟩
def conj (a : C) : C := ⟨a.re,-a.im⟩
def normSq (a : C) : I := a.re*a.re+a.im*a.im
def inv (a : C) : C := ⟨a.re/a.normSq, (-a.im)/a.normSq⟩
def bound (a : C) : I := a.normSq.sqrt

end C
end Bolza.Mirror
