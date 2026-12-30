import MFour

/-! Metric synchronization. A disagreement forces another one by
intersection theory. The two shared cuffs are opposite in both words.
At each disputed cuff the total absolute displacement is at least
one circumference. Two strict trace budgets rule this out. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}
namespace Joint.PiecesOn
variable {n : Primitive.Named g c q} {m : Match C.surface g c q rank} {x : Point}
variable (P : PiecesOn a n m x)

open CuffCost (widthAt)

def edgeIndex (c : Mark.L) (p : ℕ) := (labels c).idxOf p
def h (x : Point) (c : Mark.L) (p : ℕ) := x (cuff (edgeIndex c p))
def d (t p : ℕ) := x (twist (edgeIndex c p)) + (P.twice t p : ℝ) * h x c p

def alt (p r u v : ℕ) := (p = u ∧ r = v) ∨ (p = v ∧ r = u)

instance (p r u v : ℕ) : Decidable (alt p r u v) := by unfold alt; infer_instance

def Checks (c q : Mark.L) : Prop :=
  (∀ k : Fin 6, edgeIndex c (name c k) = k.val) ∧
  ∀ t ∈ q, ∀ u ∈ q, t ≠ u →
    ∀ p ∈ itineraryOf c t, ∀ r ∈ itineraryOf c t, r ≠ p →
    p ∈ itineraryOf c u → r ∈ itineraryOf c u →
    let w := here c (number c t)
    alt p r (w 0) (w 2) ∨ alt p r (w 1) (w 3)

instance (c q : Mark.L) : Decidable (Checks c q) := by unfold Checks; infer_instance

set_option maxHeartbeats 34000000 in
theorem check (n : Primitive.Named g c q) : Checks c q := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem index (n : Primitive.Named g c q) (i j : ℕ) :
    edgeIndex c (here c i j) = Box.Tetra.edge i j % 6 := by
  have e := (check n).1 ⟨Box.Tetra.edge i j % 6,by omega⟩
  simpa only [here,name,Nat.mod_mod] using e

theorem height (n : Primitive.Named g c q) (i j : ℕ) :
    h x c (here c i j) = widthAt x i j := by
  rw [h,index n]
  simp only [widthAt,cuff,Nat.mod_mod]

theorem displacement (t j : ℕ) :
    P.d t (here c (number c t) j) = halfTurn x (number c t) j (P.lifts t) := by
  rw [d,height n,index n]
  simp only [halfTurn,twist,Nat.mod_mod,widthAt,lifts]

theorem limitPair (J : Frames a) (win : Window x) (short : ∀ k < 19, l k < 4.19)
    {p r t u : ℕ} (ht : t ∈ q) (hu : u ∈ q) (ne : t ≠ u)
    (pt : p ∈ itineraryOf c t) (rt : r ∈ itineraryOf c t) (diff : r ≠ p)
    (pu : p ∈ itineraryOf c u) (ru : r ∈ itineraryOf c u) :
    |P.d t p| + |P.d t r| < h x c p + h x c r := by
  obtain ⟨W⟩ := P.walk J win ht
  have upper := short _ (m.early _ ((layoutFacts m.layout).2.2.2.1 ht))
  have B := CuffCost.opposite W win (number_spec n ht).1 (C.positiveLength _).le upper
  rcases (check n).2 t ht u hu ne p pt r rt diff pu ru with
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rw [P.displacement,P.displacement,height n,height n]
  · exact B.1
  · rw [add_comm,add_comm (widthAt _ _ _)]
    exact B.1
  · exact B.2
  · rw [add_comm,add_comm (widthAt _ _ _)]
    exact B.2

theorem at_dispute (win : Window x) {t u p : ℕ} (bad : P.winding t p ≠ P.winding u p) :
    2 * h x c p ≤ |P.d t p| + |P.d u p| := by
  have lower : 1.96466 ≤ h x c p := (win _ (Nat.mod_lt _ (by decide : 0 < 6))).1
  have one : (1:ℝ) ≤ |((P.winding t p - P.winding u p : ℤ) : ℝ)| := by
    have nz := abs_pos.mpr (sub_ne_zero.mpr bad)
    exact_mod_cast (show (1:ℤ) ≤ |P.winding t p - P.winding u p| by omega)
  have e : P.d t p - P.d u p =
      (↑(P.winding t p - P.winding u p) : ℝ) * (2 * h x c p) := by
    rw [d,d,twice,twice]
    push_cast
    ring
  refine le_trans ?_ (abs_sub _ _)
  have pos : 0 ≤ 2 * h x c p := by linarith only [lower]
  rw [e,abs_mul,abs_of_nonneg pos]
  exact le_mul_of_one_le_left pos one

theorem sync (J : Frames a) (win : Window x) (short : ∀ k < 19, l k < 4.19) :
    P.Together := by
  intro p hp t ht u hu pt pu
  by_contra bad
  have ne : t ≠ u := fun e => bad (by rw [e])
  obtain ⟨r,diff,rt,ru,bad'⟩ := P.second J hp ht hu pt pu bad
  linarith only [P.limitPair J win short ht hu ne pt rt diff pu ru,
    P.limitPair J win short hu ht ne.symm pu ru diff pt rt,
    P.at_dispute win bad,P.at_dispute win bad']

def fromShort (J : Frames a) (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    PantsWords D n m x :=
  P.words J (P.sync J (P.window sys short) short)

#print axioms limitPair
#print axioms sync
#print axioms fromShort
end Joint.PiecesOn
end
end Klein.Pants.Weave.Paving
