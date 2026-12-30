import HTTable
namespace Klein.Spline
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving Inhabited

def heads : List ℤ := [5262940,5117164,4713145,4133463,3473331,2811402,2199087,1663155,
  1213034,847759,560947,343960,187498,83102,21493,0]
def speed : List ℤ := [0,145776,258243,321439,338693,323236,289079,246853,203268,162007,
  124805,92182,64280,40116,21493,0]
def F (i : ℕ) : Quad :=
  ⟨heads.getD i 0, -2*(speed.getD i 0), speed.getD i 0 - speed.getD (i+1) 0⟩

def K (i : ℕ) : Quad :=
  let f := F i
  let x := (i:ℤ)
  ⟨26779329066*f.a+10000000000*(2*(36+x*x)*f.c+2*x*f.b),
   26779329066*f.b+10000000000*(2*f.b+8*x*f.c),86779329066*f.c⟩

def moments (f : Quad) : Quad :=
  ⟨60*f.a+30*f.b+20*f.c,30*f.a+20*f.b+15*f.c,20*f.a+15*f.b+12*f.c⟩

def shift (i : ℕ) (f : Quad) : Quad :=
  let x := (i:ℤ)
  let m := moments f
  ⟨m.a,x*m.a+m.b,x*x*m.a+2*x*m.b+m.c⟩

def massI (i : ℕ) : ℤ := 2*(moments (F i)).a
def selfI (i : ℕ) : ℤ :=
  let p := F i
  let m := moments (K i)
  2*(p.a*m.a + p.b*m.b + p.c*m.c)

def Quad.good (p : Quad) : Bool :=
  decide (0 ≤ p.a ∧ 0 ≤ 2*p.a+p.b ∧ 0 ≤ p.a+p.b+p.c)

def valid (i : ℕ) : Bool :=
  let p := F i
  p.good && (K i).good &&
    decide (p.a+p.b+p.c = heads.getD (i+1) 0 ∧ p.b+2*p.c = -2*(speed.getD (i+1) 0))

def line (i j : ℕ) (flip : Bool) : Line :=
  (tangents.getD i []).getD (2*j+(if flip then 1 else 0)) ⟨0,0⟩

def Line.good (p : Line) := decide (0 ≤ p.a ∧ -4*p.a ≤ p.b ∧ p.b ≤ 4*p.a)

def expand (f k : Quad) (p : Line) (e : ℤ) : Six :=
  let l := 36*f.a*k.a
  let u := l+f.c*k.a+f.a*k.c
  let w := 2*e*f.b*k.b
  let r := 10000*u+7900*w-6241*l
  let s := 10000*w-15800*l
  let t := -10000*l
  let a := p.a
  let b := p.b
  let A := a*a*a
  let B := 3*a*a*b
  let C := 3*a*b*b
  let D := b*b*b
  ⟨3000000000000*l*a-r*A,3000000000000*l*b-r*B-s*A,-r*C-s*B-t*A,
    -r*D-s*C-t*B,-s*D-t*C,-t*D⟩

def block (i j : ℕ) (flip : Bool) : Six :=
  expand (shift i (F i)) (shift j (K j)) (line i j flip) (if flip then -1 else 1)

def plus (p q : Six) : Six :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e,p.f+q.f⟩
def accumulate (f : ℕ → Six) : ℕ → Six
  | 0 => ⟨0,0,0,0,0,0⟩
  | n+1 => plus (accumulate f n) (f n)
def row (i : ℕ) := accumulate (fun j => plus (block i j false) (block i j true)) 15
def refRow (i : ℕ) := totals.getD i ⟨0,0,0,0,0,0⟩
def checkRow (i : ℕ) :=
  ((List.range 15).all (fun j => (line i j false).good && (line i j true).good)) &&
  decide (row i = refRow i)

theorem cells_ok : (List.range 15).all valid = true := by decide +kernel
theorem total_ok : accumulate refRow 15 = expected := by decide +kernel
theorem mass_ok : ((List.range 15).map massI).sum = 3600001200 := by decide +kernel
theorem self_ok : ((List.range 15).map selfI).sum = 145145345116569608090196032 := by decide +kernel
end Klein.Spline
