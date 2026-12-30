import LGSlots

/-! # Deck classes on the marked surface

Each tour is a fixed base word followed by powers of based cuff
loops. The paths carrying those loops to the base point disappear
in homology. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
open Strip

structure Deck (a : Surface l) where
  Γ : Type
  [group : Group Γ]
  H : Γ →* Multiplicative Coordinates
  axis : ℕ → Γ
  axial : ∀ n, (H (axis n)).toAdd = a.v n
  length : Γ → ℝ
  root : Γ → ℕ
  laps : Γ → ℤ
  power : ∀ γ, ∃ b : Γ, γ = b * axis (root γ) ^ laps γ * b⁻¹
  period : ∀ γ, length γ = ((laps γ).natAbs : ℝ) * l (root γ)
  primitive : ∀ n (b : Γ) e, Mark.Sign e → root (b * axis n ^ e * b⁻¹) = n

attribute [instance] Deck.group

namespace Deck
variable (d : Deck a)
def ab (u : d.Γ) := (d.H u).toAdd

theorem ab_mul (u v : d.Γ) : d.ab (u*v) = d.ab u + d.ab v := by
  simp [ab]

theorem ab_power (u : d.Γ) (z : ℤ) : d.ab (u ^ z) = z • d.ab u := by
  simp [ab]

theorem ab_conj (u v : d.Γ) : d.ab (u*v*u⁻¹) = d.ab v := by
  simp [ab]

theorem decomposition (γ : d.Γ) :
    d.ab γ = d.laps γ • a.v (d.root γ) := by
  obtain ⟨b,e⟩ := d.power γ
  calc
    _ = d.ab (b * d.axis (d.root γ) ^ d.laps γ * b⁻¹) := congrArg d.ab e
    _ = _ := by rw [ab_conj,ab_power];exact congrArg (_ • ·) (d.axial _)

end Deck

structure Tours (d : Deck a) (c : Mark.L) (rank : ℕ → ℕ) where
  initial : ℕ → d.Γ
  direction : ℕ → ℤ
  sign : ∀ p ∈ c, Mark.Sign (direction p)
  path : ℕ → ℕ → d.Γ
  incidence : ∀ j < 7, ∀ p ∈ c,
    form (d.ab (initial j)) (direction p • a.v (rank p)) = flow c j p

namespace Tours
variable {d : Deck a} (s : Tours d c rank)
def side (p : ℕ) := s.direction p • a.v (rank p)
def loop (j p : ℕ) :=
  s.path j p * (d.axis (rank p)) ^ s.direction p * (s.path j p)⁻¹

def letter (j : ℕ) (r : Lift) (p : ℕ) :=
  (s.loop j p) ^ (-(spin j r p * flow c j p))

def word (j : ℕ) (r : Lift) :=
  s.initial j * ((slots c j).map (s.letter j r)).prod

def sum (j : ℕ) (t : Lift) (w : Mark.L) : Coordinates :=
  (w.map fun p => (t p * flow c j p) • s.side p).sum

theorem letters (j : ℕ) (r : Lift) (w : Mark.L) :
    d.ab ((w.map (s.letter j r)).prod) = -s.sum j (spin j r) w := by
  induction w with
  | nil => simp [sum,Deck.ab]
  | cons p w h =>
    rw [List.map_cons,List.prod_cons,d.ab_mul,h,letter,d.ab_power,loop,d.ab_conj,d.ab_power]
    simp only [sum,List.map_cons,List.sum_cons,neg_smul,neg_add,side,Deck.ab,d.axial]

theorem read_word (j : ℕ) (r : Lift) :
    d.ab (s.word j r) = d.ab (s.initial j) - s.sum j (spin j r) (slots c j) := by
  rw [word,d.ab_mul,s.letters,sub_eq_add_neg]

theorem support (j : ℕ) (r v : Lift) (e : ∀ p ∈ slots c j, r p = v p) :
    s.word j r = s.word j v := by
  unfold word
  rw [List.map_congr_left (l:=slots c j) (f:=s.letter j r) (g:=s.letter j v)
    (fun p hp => by simp only [letter,spin,e p hp])]

#print axioms read_word
end Tours

end
end Klein.Pants.Weave

