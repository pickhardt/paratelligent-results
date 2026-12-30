import ColumnCore

/-! Reflected trial column in the quotient by y^120, y = 2x-1.
Coefficients are stored in ascending order. Every product is truncated
after the coefficient of y^119, including the shared radial powers. -/
namespace Klein.Column
open Ball
abbrev P := Array Ball
def depth : Nat := 120
def polyCoeff (f : P) (j : Nat) := f[j]?.getD 0
def addP (a b : P) : P :=
  Array.ofFn fun k : Fin (max a.size b.size) => polyCoeff a k + polyCoeff b k
def subP (a b : P) := addP a (b.map Neg.neg)
def scale (a : Ball) (b : P) := b.map (a * ·)
def barP (a : P) := a.map bar
def mulP (a b : P) : P :=
  Array.ofFn fun k : Fin (min depth (a.size+b.size-1)) =>
    Id.run do
      let mut z : Ball := 0
      for i in [(k.val+1-b.size):(min a.size (k.val+1))] do
        z := z + polyCoeff a i * polyCoeff b (k.val-i)
      return z

def powers (f : P) (n : Nat) : Array P := Id.run do
  let mut p : P := #[1]
  let mut ps := #[p]
  for _ in [:n] do
    p := mulP p f
    ps := ps.push p
  return ps

def half : Ball := (1:Ball).div 1

def radial (n : Nat) : Array Ball := Id.run do
  let mut a : Ball := 0
  let mut b : Ball := 0
  let mut c : Ball := 1
  let mut cs := #[c]
  for k in [1:51] do
    a := a+c
    b := b+a
    c := ((lit (-L) 0)*b).div (k*(k+n)-1)
    cs := cs.push c
  return cs

/-- Powers are shared across angular orders. -/
def polyEval (f : Array Ball) (xp : Array P) : P := Id.run do
  let mut p := #[]
  for k in [:f.size] do
    p := addP p (scale (polyCoeff f k) (xp[k]?.getD #[]))
  return p

def deriv (f : Array Ball) : Array Ball :=
  Array.ofFn fun i : Fin (f.size-1) => nat (i.val+1)*polyCoeff f (i.val+1)

def cw (a : Ball) : P := Id.run do
  let mut c := param 7
  let mut xs := #[c]
  for k in [:depth-1] do
    c := (a*c).div k
    xs := xs.push c
  return xs

structure Edge where
  z : P
  d : P
  speed : Ball

def edge (s : Nat) : Edge :=
  if s=0 then ⟨scale (param 3 * param 8) #[half,half],#[param 8],param 3⟩
  else if s=1 then ⟨scale (param 2) #[half,half],#[1],param 2⟩
  else
    let r := param 1
    let u := param 4
    let w := cw (-(param 10)*u*half)
    ⟨subP #[param 0] (scale r w),scale (param 10) w,r*u⟩

structure Field where
  f : P
  t : P
  u : P
  deriving Inhabited

def entry (d : P) (xp zs : Array P) (n : Nat) : Field :=
  let f := radial n
  let p := polyEval f xp
  let q := polyEval (deriv f) xp
  let z := zs[n]?.getD #[]
  let r := if n=0 then mulP (barP (zs[1]?.getD #[])) q else
    let rp := Array.ofFn fun j : Fin 51 =>
      nat (n+j.val)*polyCoeff f j.val
    mulP (zs[n-1]?.getD #[]) (polyEval rp xp)
  let a := mulP d r
  let b := mulP (barP d) (mulP (zs[n+1]?.getD #[]) q)
  ⟨mulP z p, addP a b, scale (param 10) (subP a b)⟩

def Field.plus (a b : Field) : Field :=
  ⟨addP a.f b.f,addP a.t b.t,addP a.u b.u⟩

def Field.project (a b : Ball) (e : Field) : Field :=
  let f := fun p => addP (scale a p) (scale b (barP p))
  ⟨f e.f, f e.t, f e.u⟩

def amplitude (i : Nat) : Ball :=
  let a := amplitudes[i]?.getD (0,0)
  lit a.1 a.2

def sumModes (es : Array Field) (k : Nat) : Field := Id.run do
  let mut out : Field := ⟨#[],#[],#[]⟩
  for i in [:modes.length] do
    let (n,inf) := modes[i]?.getD (0,false)
    if inf == (k==7) then
      let a := amplitude i
      let v := if inf then 1 else (param 6).pow ((n*k)%7)
      let w := if inf then 1 else (param 6).pow ((n*(7-k))%7)
      out := out.plus ((es[n]?.getD default).project (a*v) (a*w))
  return out

def edgeFields (e : Edge) : Array Field :=
  let zs := powers e.z 69
  let xp := powers (mulP e.z (barP e.z)) 50
  let es := Array.ofFn (fun n : Fin 69 => entry e.d xp zs n)
  Array.ofFn fun k : Fin 8 => sumModes es k

def integral (f : P) : Ball := Id.run do
  let mut v : Ball := 0
  for i in [:60] do
    v := v + (polyCoeff f (2*i)).div (2*i)
  return v

abbrev Mat := Array Ball
def matrixOf (f : Nat → Nat → Ball) : Mat :=
  Array.ofFn fun k : Fin 64 => f (k.val/8) (k.val%8)
def mat (a : Mat) (i j : Nat) := polyCoeff a (8*i+j)
def integralMatrix (e : Edge) (v : Array Field) : Mat :=
  let w := scale (e.speed*half) (subP #[1] (mulP e.z (barP e.z)))
  let t := v.map (fun z => mulP w z.t)
  let u := v.map (fun z => barP z.u)
  let a := matrixOf fun i j => integral (mulP (t[i]?.getD #[]) (u[j]?.getD #[]))
  matrixOf fun i j => mat a i j + (mat a j i).bar

end Klein.Column
