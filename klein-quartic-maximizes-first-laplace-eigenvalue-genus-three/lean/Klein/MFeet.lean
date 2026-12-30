import CMGlue
import LGSlots

/-! # The two feet at each visited cuff

The positive rim on port i runs from the seam with its predecessor
to the seam with its successor. Use the order in the actual hexagons,
including for reverse traversals. This fixes the conversion between
strip coordinates and the powers of the cuff loop. -/
namespace Klein.Pants.Weave.Paving.Rim
open Box Box.Tetra Mark Pf Pf.Homology Primitive Strip Hexagonal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

variable {g c q : Mark.L} {j p : ℕ}

/-- The index of the cuff in the directed circuit. -/
def step (c : Mark.L) (j p : ℕ) := (slots c j).idxOf p

def edgeNo (c : Mark.L) (j p : ℕ) (k : ℕ) : Fin 6 :=
  ⟨(Box.Tetra.edge (Strip.index j) (step c j p + k)) % 6, by omega⟩

def source (c : Mark.L) (j p : ℕ) : Port :=
  if flow c j p = 1 then origin (edgeNo c j p 0) else target (edgeNo c j p 0)

def sink (c : Mark.L) (j p : ℕ) : Port :=
  if flow c j p = 1 then target (edgeNo c j p 0) else origin (edgeNo c j p 0)

def previous (c : Mark.L) (j p : ℕ) :=
  edgeNo c j p (count (Strip.index j) - 1)

def following (c : Mark.L) (j p : ℕ) := edgeNo c j p 1

def footBit (a : Port) (b : Fin 6) : ℤ :=
  if edgeAt a.1 (a.2+1) = b then 1 else 0

def entry (c : Mark.L) (j p : ℕ) := footBit (source c j p) (previous c j p)
def depart (c : Mark.L) (j p : ℕ) := footBit (sink c j p) (following c j p)

def Joint (a : Port) (b : Fin 6) (x : ℤ) : Prop :=
  (x = 0 ∧ edgeAt a.1 (a.2-1) = b) ∨ (x = 1 ∧ edgeAt a.1 (a.2+1) = b)

instance (a : Port) (b : Fin 6) (x : ℤ) : Decidable (Joint a b x) := by
  unfold Joint
  infer_instance

def Row (c : Mark.L) (j p : ℕ) : Prop :=
  name c (edgeNo c j p 0).val = p ∧
  (flow c j p = 1 ∨ flow c j p = -1) ∧
  Joint (source c j p) (previous c j p) (entry c j p) ∧
  Joint (sink c j p) (following c j p) (depart c j p) ∧
  (if j < 4 then entry c j p + depart c j p = 1
            else entry c j p = depart c j p) ∧
  ∀ i : Fin 7, 4 ≤ j → 4 ≤ i.val → i.val ≠ j → p ∈ slots c i.val →
    entry c j p + entry c i.val p = 1

instance (c : Mark.L) (j p : ℕ) : Decidable (Row c j p) := by
  unfold Row
  infer_instance

theorem table (n : Primitive.Named g c q) :
    ∀ i : Fin 7, ∀ p ∈ slots c i.val, Row c i.val p := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem feet (n : Primitive.Named g c q) (hj : j < 7) (hp : p ∈ slots c j) :
    Joint (source c j p) (previous c j p) (entry c j p) ∧
    Joint (sink c j p) (following c j p) (depart c j p) := by
  have r := table n ⟨j,hj⟩ p hp
  exact ⟨r.2.2.1,r.2.2.2.1⟩

theorem different (n : Primitive.Named g c q) (hj : j < 7) (hp : p ∈ slots c j)
    {i : ℕ} (hi : i < 7) (hj' : 4 ≤ j) (hi' : 4 ≤ i) (ne : i ≠ j) (hp' : p ∈ slots c i) :
    entry c j p + entry c i p = 1 :=
  (table n ⟨j,hj⟩ p hp).2.2.2.2.2 ⟨i,hi⟩ hj' hi' ne hp'

def correction (c : Mark.L) (j p : ℕ) :=
  (entry c j p + depart c j p + Strip.base j) / 2

def fromRaw (c : Mark.L) (j p : ℕ) (z : ℤ) := z - correction c j p

theorem offset (n : Primitive.Named g c q) (hj : j < 7) (hp : p ∈ slots c j) :
    entry c j p + depart c j p + Strip.base j = 2 * correction c j p := by
  have r := (table n ⟨j,hj⟩ p hp).2.2.2.2.1
  change (if j < 4 then entry c j p + depart c j p = 1
                    else entry c j p = depart c j p) at r
  unfold correction Strip.base
  split <;> split at r <;> omega

/-- In the lift of the source rim the target coordinate t appears at u−t.
The base displacement is u on a quadrilateral and u+h on a triangle. -/
theorem displacement (n : Primitive.Named g c q) (hj : j < 7) (hp : p ∈ slots c j)
    (h u : ℝ) (z : ℤ) :
    u - (entry c j p : ℝ)*h - (depart c j p : ℝ)*h + z*(2*h) =
      u + (Strip.base j : ℝ)*h + (fromRaw c j p z : ℝ)*(2*h) := by
  have e : (entry c j p : ℝ) + (depart c j p : ℝ) + (Strip.base j : ℝ) =
      2 * (correction c j p : ℝ) := by exact_mod_cast offset n hj hp
  rw [fromRaw,Int.cast_sub]
  linear_combination -h * e

/-- Stretching a cuff to a cylinder, reflect each level r about r*u.
At r=0 this negates the source coordinate. At r=1 the target
coordinate u−x is negated. -/
def reflection (u r x : ℝ) := 2*r*u - x

theorem reflectTwice (u r x : ℝ) :
    reflection u r (reflection u r x) = x := by unfold reflection; ring

theorem reflectLift (u r x h : ℝ) (k : ℤ) :
    reflection u r (x + k*(2*h)) = reflection u r x - k*(2*h) := by
  unfold reflection
  ring

theorem reflectEnds (u s t : ℝ) :
    reflection u 0 s = -s ∧ reflection u 1 (u-t) = u - (-t) := by
  unfold reflection
  constructor <;> ring

theorem reflectTurn (u h s : ℝ) (b k : ℤ) :
    reflection u 1 (s + (u + (b:ℝ)*h + k*(2*h))) - reflection u 0 s =
    u + (b:ℝ)*h + ((-b-k : ℤ) : ℝ)*(2*h) := by
  unfold reflection
  push_cast
  ring

theorem mirrorIndex (n : Primitive.Named g c q) (hj : j < 7) (hp : p ∈ slots c j)
    (z : ℤ) :
    fromRaw c j p (entry c j p + depart c j p - z) =
    -Strip.base j - fromRaw c j p z := by
  have := offset n hj hp
  unfold fromRaw
  omega


/-- A lifted end of a strand is identified with the departing foot t
by the actual rim gluing. The foot uses the positive sheet. -/
def EndLift (h u t x : ℝ) : Prop :=
  ∃ (b : Bool) (v : ℝ), matchAt h u b true v t ∧
    ∃ k : ℤ, x = Hexagonal.signed b v + k * (2*h)

theorem bankLift {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ (b : Bool) (v : ℝ), v ∈ Set.Icc (0:ℝ) h ∧
      ∃ k : ℤ, x = Hexagonal.signed b v + k * (2*h) := by
  let k := ⌊(x+h)/(2*h)⌋
  let r := x - k * (2*h)
  have pos : 0 < 2*h := by positivity
  have lo : k * (2*h) ≤ x+h := (le_div_iff₀ pos).mp (Int.floor_le _)
  have hi : x+h < (k+1 : ℝ)*(2*h) := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one _)
  by_cases z : 0 ≤ r
  · refine ⟨true,r,⟨z,?_⟩,k,?_⟩
    · unfold r
      linarith
    · simp [Hexagonal.signed,r]
  · refine ⟨false,-r,⟨by linarith,?_⟩,k,?_⟩
    · unfold r
      linarith
    · simp [Hexagonal.signed,r]

theorem endLift_iff {h u t x : ℝ} (hh : 0 < h) :
    EndLift h u t x ↔ t ∈ Set.Icc (0:ℝ) h ∧ ∃ z : ℤ, x = u - t + z * (2*h) := by
  constructor
  · rintro ⟨b,v,⟨_,ht,n,e⟩,k,rfl⟩
    refine ⟨ht,n+k,?_⟩
    simp only [Hexagonal.signed,if_true] at e ⊢
    push_cast
    linarith
  · rintro ⟨ht,z,e⟩
    obtain ⟨b,v,hv,k,eq⟩ := bankLift hh x
    refine ⟨b,v,⟨hv,ht,z-k,?_⟩,k,eq⟩
    simp only [Hexagonal.signed,if_true] at eq ⊢
    push_cast
    linarith

/-- Reading the same strand in the other rim coordinate preserves
its displacement. This rule permits comparing opposite traversals. -/
theorem reverseLift {h u s t d : ℝ} (hh : 0 < h) (hs : s ∈ Set.Icc (0:ℝ) h)
    (ht : t ∈ Set.Icc (0:ℝ) h) :
    EndLift h u t (s+d) ↔ EndLift h u s (t+d) := by
  rw [endLift_iff hh,endLift_iff hh]
  constructor
  · rintro ⟨_,z,e⟩
    exact ⟨hs,z,by linarith⟩
  · rintro ⟨_,z,e⟩
    exact ⟨ht,z,by linarith⟩

theorem classifyLift (n : Primitive.Named g c q) (hj : j < 7) (hp : p ∈ slots c j)
    {h u d : ℝ} (hh : 0 < h)
    (e : EndLift h u (depart c j p * h) (entry c j p * h + d)) :
    ∃! k : ℤ, d = u + (Strip.base j : ℝ)*h + k*(2*h) := by
  obtain ⟨_,z,eq⟩ := (endLift_iff hh).mp e
  have hz : d = u + (Strip.base j : ℝ)*h + (fromRaw c j p z : ℝ)*(2*h) := by
    rw [← displacement n hj hp]
    linarith
  refine ⟨_,hz,?_⟩
  intro k hk
  have f : (k:ℝ)*(2*h) = (fromRaw c j p z : ℝ)*(2*h) := by linarith
  exact_mod_cast (mul_right_cancel₀ (by positivity : (2:ℝ)*h ≠ 0) f)

#print axioms reverseLift
#print axioms classifyLift

#print axioms displacement
#print axioms mirrorIndex
#print axioms reflectTurn
end
end Klein.Pants.Weave.Paving.Rim
