import MirrorArithCore
/-! The finite mirror checker. All computations use integer intervals.
The ordinary Lean definitions can be compiled without loading mathlib. -/
namespace Bolza.Mirror

structure Vec (α : Type) where
  arr : Array α
  fallback : Nat → α

@[noinline] def tab {α : Type} (n : Nat) (f : Nat → α) : Vec α :=
  ⟨Array.ofFn (fun i : Fin n => f i), f⟩
def Vec.get {α : Type} (v : Vec α) (k : Nat) : α :=
  if h : k < v.arr.size then v.arr[k] else v.fallback k

def total {α : Type} [Zero α] [Add α] (f : Nat → α) : Nat → α
  | 0 => 0
  | n+1 => total f n + f n

def powC (a : C) : Nat → C
  | 0 => 1
  | n+1 => powC a n * a

def powI (a : I) : Nat → I
  | 0 => 1
  | n+1 => powI a n * a

def pB : I :=
  let s := (I.rat 2 1).sqrt
  (s - 1).sqrt / (1 + (I.rat 2 1 - s).sqrt)

def ctrB (j : Nat) : C := C.imag * C.ofI (I.rat (8*j+4) 100)

def invB (j : Nat) : Vec C :=
  let v := (1 + C.ofI pB * ctrB j).inv
  tab 56 fun k => v * powC (-(C.ofI pB * v)) k

def diskB (j : Nat) : Vec C :=
  let u := invB j
  tab 56 fun k => (C.ofI pB + ctrB j) * u.get k + if k=0 then 0 else u.get (k-1)

def mulB (f g : Vec C) : Vec C :=
  tab 56 fun k => total (fun a => f.get a * g.get (k-a)) (k+1)

def powRow (f : Vec C) : Nat → Vec C
  | 0 => tab 56 fun k => if k=0 then 1 else 0
  | n+1 => mulB (powRow f n) f

/-- Each new row comes from one truncated Cauchy product. Tables keep
the original function outside the cached range for extensional proofs. -/
def accumulate (f : Vec C) : Nat → Vec (Vec C)
  | 0 => tab 1 (powRow f)
  | n+1 =>
    let u := accumulate f n
    let v := mulB (u.get n) f
    tab (n+2) fun m => if m=n+1 then v else u.get m

def powersB (j : Nat) := accumulate (diskB j) 64

def numer (j : Nat) : Nat := [1775001,1667520,1348020,836583][j]?.getD 0
def radiusB (j : Nat) := I.rat (numer j) 10000000

end Bolza.Mirror
