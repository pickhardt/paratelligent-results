import Std

/- A bit encodes a minus sign. Bit zero is the constant minus sign.
An edge has one bit shared by both orientations. All arithmetic here is
kernel reduction on natural numbers, including the certificate checker. -/
namespace Klein.Pf
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def cross (x y : Nat) : Bool :=
  let d := ((x >>> 3) &&& y) ^^^ ((y >>> 3) &&& x)
  ((d ^^^ (d >>> 1) ^^^ (d >>> 2)) &&& 1) == 1

def edge (x y : Nat) : Nat := 1 <<< (1 + min x y * 64 + max x y)
def oriented (x y : Nat) := edge x y ^^^ (if x > y then 1 else 0)

/-- Expansion along the first row. The remaining labels retain their order.
A term is the parity mask of the four entries and the permutation sign. -/
def expand : Nat → List Nat → List Nat
  | 0, xs => if xs.isEmpty then [0] else []
  | _+1, [] => []
  | k+1, x::xs => xs.zipIdx.flatMap fun (y,j) =>
    if cross x y then
      (expand k (xs.eraseIdx j)).map (fun m => (oriented x y ^^^ (j % 2)) ^^^ m)
    else []

structure Sign where
  bit : Nat → Bool
  unit : bit 1 = true
  add : ∀ x y, bit (x ^^^ y) = (bit x ^^ bit y)

def evalBits (b : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => m.testBit 0
  | k+1 => evalBits b m k ^^ (m.testBit (k+1) && b (k+1))

theorem evalAdd (b : Nat → Bool) (x y n : Nat) :
    evalBits b (x ^^^ y) n = (evalBits b x n ^^ evalBits b y n) := by
  induction n with
  | zero => exact Nat.testBit_xor _ _ _
  | succ n ih =>
    simp only [evalBits,Nat.testBit_xor,ih]
    cases evalBits b x n <;> cases evalBits b y n <;>
      cases x.testBit (n+1) <;> cases y.testBit (n+1) <;> cases b (n+1) <;> rfl

theorem evalOne (b : Nat → Bool) (n : Nat) : evalBits b 1 n = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evalBits,ih,Nat.testBit_succ]; simp

def fromBits (b : Nat → Bool) : Sign :=
  ⟨fun m => evalBits b m 4096, evalOne b _,fun x y => evalAdd b x y _⟩

def total (s : Sign) : List Nat → Int
  | [] => 0
  | m::ms => (if s.bit m then -1 else 1) + total s ms

/-- Vanishing of the order-eight Pfaffians of the indicated skew data.
Only this consequence of rank at most six is needed. -/
def RankSix (g : List Nat) (s : Sign) : Prop :=
  ∀ t : List Nat, t.length = 8 → t.Nodup → (∀ i ∈ t, i ∈ g) → total s (expand 4 t) = 0

def row (t : List Nat) : Nat :=
  match expand 4 t with
  | [a,b] => a ^^^ b ^^^ 1
  | _ => 0

def good (g t : List Nat) : Bool :=
  t.length == 8 && decide t.Nodup && t.all (fun i => g.contains i)

theorem Sign.zero (s : Sign) : s.bit 0 = false := by
  have h := s.add 1 1
  rw [s.unit] at h
  exact h

theorem rowSound {g : List Nat} {s : Sign} (h : RankSix g s)
    (t : List Nat) (ok : good g t = true) : s.bit (row t) = false := by
  simp [good] at ok
  have z := h t ok.1.1 ok.1.2 ok.2
  unfold row
  split
  next a b e =>
    rw [e] at z
    rw [s.add,s.add,s.unit]
    cases ha : s.bit a <;> cases hb : s.bit b <;> simp [total,ha,hb] at z ⊢
  next => exact s.zero

def combine (rows : List Nat) (ids : List Nat) :=
  ids.foldr (fun i r => rows.getD i 0 ^^^ r) 0

theorem cancel {g : List Nat} {s : Sign} (h : RankSix g s)
    {ts : List (List Nat)} (valid : ts.all (good g) = true) (ids : List Nat) :
    s.bit (combine (ts.map row) ids) = false := by
  induction ids with
  | nil => exact s.zero
  | cons i ids ih =>
    have h0 : s.bit ((ts.map row).getD i 0) = false := by
      simp only [List.getD,List.getElem?_map]
      cases e : ts[i]? with
      | none => exact s.zero
      | some t => exact rowSound h t (List.all_eq_true.mp valid _ (List.mem_of_getElem? e))
    change s.bit (_ ^^^ combine (ts.map row) ids) = false
    rw [s.add,h0,ih]; rfl

theorem reject {g : List Nat} (ts : List (List Nat)) (ids : List Nat)
    (valid : ts.all (good g) = true) (cert : combine (ts.map row) ids = 1) :
    ∀ s, ¬ RankSix g s := by
  intro s h
  have c := cancel h valid ids
  rw [cert,s.unit] at c
  contradiction

def Equivalent (g : List Nat) (s t : Sign) : Prop :=
  ∃ (u : Nat → Bool) (z : Bool), ∀ i ∈ g, ∀ j ∈ g, cross i j = true →
    (s.bit (edge i j) ^^ t.bit (edge i j)) = ((u i ^^ u j) ^^ z)

def UniqueSigns (g : List Nat) : Prop :=
  ∀ s t, RankSix g s → RankSix g t → Equivalent g s t

def diff (s t : Sign) (x : Nat) := s.bit x ^^ t.bit x

theorem addDiff (s t : Sign) (x y : Nat) :
    diff s t (x ^^^ y) = (diff s t x ^^ diff s t y) := by
  unfold diff
  rw [s.add, t.add]
  cases s.bit x <;> cases t.bit x <;> cases s.bit y <;> cases t.bit y <;> rfl

def mask (p : Nat → Nat) (f i j : Nat) := edge i j ^^^ ((p i ^^^ p j) ^^^ f)

def verify (g : List Nat) (ts : List (List Nat)) (p : Nat → Nat) (f : Nat)
    (w : Nat → Nat → List Nat) : Bool :=
  let rows := ts.map row
  g.all fun i => g.all fun j =>
    if cross i j then (mask p f i j ^^^ combine rows (w i j)) ≤ 1 else true

theorem unique {g : List Nat} (ts : List (List Nat)) (p : Nat → Nat)
    (f : Nat) (w : Nat → Nat → List Nat) (valid : ts.all (good g) = true)
    (cert : verify g ts p f w = true) : UniqueSigns g := by
  intro s t hs ht
  refine ⟨fun i => diff s t (p i), diff s t f, ?_⟩
  intro i hi j hj h
  have e := List.all_eq_true.mp (List.all_eq_true.mp cert i hi) j hj
  simp only [h,if_true,decide_eq_true_eq] at e
  let r := combine (ts.map row) (w i j)
  have z : ∀ n : Nat, n ≤ 1 → diff s t n = false := by
    intro n hn
    have a : n = 0 ∨ n = 1 := by omega
    rcases a with a|a <;> rw [a] <;> simp [diff,Sign.zero,Sign.unit]
  have b := z (mask p f i j ^^^ r) e
  have d : diff s t r = false := by
    unfold diff r
    rw [cancel hs valid, cancel ht valid]; rfl
  unfold mask at b
  rw [addDiff,d,addDiff,addDiff s t (p i ^^^ p j),addDiff s t (p i)] at b
  change diff s t (edge i j) = _
  revert b
  generalize diff s t (edge i j) = a
  generalize (diff s t (p i) ^^ diff s t (p j) ^^ diff s t f) = q
  cases a <;> cases q <;> decide

end Klein.Pf
