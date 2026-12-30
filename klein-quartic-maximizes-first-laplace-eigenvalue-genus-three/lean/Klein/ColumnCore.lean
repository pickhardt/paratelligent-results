import ColumnData
import ColumnConstants

/-! Complex balls on the decimal grid. The model's interpretation is carried
by a proposition. Compiled evaluation therefore needs only the integer data. -/
namespace Klein.Column
structure Raw where
  r : Int
  i : Int
  e : Int
  deriving Repr, Inhabited

namespace Raw
def size (a : Raw) : Int := a.r.natAbs + (a.i.natAbs : Int)
def add (a b : Raw) : Raw := ⟨a.r+b.r,a.i+b.i,a.e+b.e⟩
def neg (a : Raw) : Raw := ⟨-a.r,-a.i,a.e⟩
def bar (a : Raw) : Raw := ⟨a.r,-a.i,a.e⟩
def mul (a b : Raw) : Raw :=
  let m := (a.size+a.e)*b.e + b.size*a.e
  ⟨(a.r*b.r-a.i*b.i)/D,(a.r*b.i+a.i*b.r)/D,m/D + 3⟩
def div (a : Raw) (n : Nat) : Raw :=
  let q := (n:Int) + 1
  ⟨a.r/q,a.i/q,a.e/q+3⟩
def lit (r i : Int) : Raw := ⟨r,i,0⟩
def param (n : Nat) : Raw :=
  let p := constant n
  ⟨p.1 * 10^78,p.2 * 10^78,10^80⟩
end Raw

/-- An interpretation of the primitive arithmetic, with a soundness
condition at each operation. The concrete model uses complex numbers. -/
structure Model where
  K : Type
  ok : Raw → K → Prop
  add : K → K → K
  mul : K → K → K
  neg : K → K
  bar : K → K
  div : K → Nat → K
  lit : Int → Int → K
  param : Nat → K
  ha : ∀ a b x y, ok a x → ok b y → ok (a.add b) (add x y)
  hm : ∀ a b x y, ok a x → ok b y → ok (a.mul b) (mul x y)
  hn : ∀ a x, ok a x → ok a.neg (neg x)
  hb : ∀ a x, ok a x → ok a.bar (bar x)
  hd : ∀ a x n, ok a x → ok (a.div n) (div x n)
  hl : ∀ r i, ok (Raw.lit r i) (lit r i)
  hp : ∀ n, ok (Raw.param n) (param n)

structure Ball where
  raw : Raw
  denotes : (m : Model) → m.K → Prop
  proof : ∀ m, ∃ v, m.ok raw v ∧ ∀ x, denotes m x ↔ x = v

namespace Ball
noncomputable def read (a : Ball) (m : Model) : m.K := Classical.choose (a.proof m)
theorem valid (a : Ball) (m : Model) : m.ok a.raw (a.read m) :=
  (Classical.choose_spec (a.proof m)).1
theorem value (a : Ball) (m : Model) : a.denotes m (a.read m) :=
  ((Classical.choose_spec (a.proof m)).2 _).mpr rfl

def add (a b : Ball) : Ball :=
  ⟨a.raw.add b.raw,fun m x => x = m.add (a.read m) (b.read m),
    fun m => ⟨_,m.ha _ _ _ _ (a.valid m) (b.valid m),fun _ => Iff.rfl⟩⟩
def mul (a b : Ball) : Ball :=
  ⟨a.raw.mul b.raw,fun m x => x = m.mul (a.read m) (b.read m),
    fun m => ⟨_,m.hm _ _ _ _ (a.valid m) (b.valid m),fun _ => Iff.rfl⟩⟩
def neg (a : Ball) : Ball :=
  ⟨a.raw.neg,fun m x => x = m.neg (a.read m),
    fun m => ⟨_,m.hn _ _ (a.valid m),fun _ => Iff.rfl⟩⟩
def bar (a : Ball) : Ball :=
  ⟨a.raw.bar,fun m x => x = m.bar (a.read m),
    fun m => ⟨_,m.hb _ _ (a.valid m),fun _ => Iff.rfl⟩⟩
def div (a : Ball) (n : Nat) : Ball :=
  ⟨a.raw.div n,fun m x => x = m.div (a.read m) n,
    fun m => ⟨_,m.hd _ _ _ (a.valid m),fun _ => Iff.rfl⟩⟩
def lit (r i : Int) : Ball :=
  ⟨Raw.lit r i,fun m x => x = m.lit r i,
    fun m => ⟨_,m.hl r i,fun _ => Iff.rfl⟩⟩
def param (n : Nat) : Ball :=
  ⟨Raw.param n,fun m x => x = m.param n,
    fun m => ⟨_,m.hp n,fun _ => Iff.rfl⟩⟩
instance : Zero Ball := ⟨lit 0 0⟩
instance : OfNat Ball 1 := ⟨lit D 0⟩
instance : Inhabited Ball := ⟨0⟩
instance : Add Ball := ⟨add⟩
instance : Neg Ball := ⟨neg⟩
instance : Sub Ball := ⟨fun a b => a + -b⟩
instance : Mul Ball := ⟨mul⟩
def nat (n : Nat) := lit (n*D) 0
def pow (a : Ball) : Nat → Ball
  | 0 => 1
  | n+1 => pow a n * a
end Ball
end Klein.Column
