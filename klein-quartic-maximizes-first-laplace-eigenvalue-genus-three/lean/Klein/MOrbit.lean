import MPair

/-! Read the length of one quadrilateral before identifying any
of its full turns with those of another curve. -/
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


def number (c : Mark.L) (t : ℕ) := Strip.index (circuitOf c t)

theorem number_spec {t : ℕ} (n : Primitive.Named g c q) (ht : t ∈ q) :
    12 ≤ number c t ∧ number c t < 15 ∧ which (number c t) = (circuitOf c t).val := by
  have h := (Transit.quads n t ht).2.1
  have k := (circuitOf c t).isLt
  unfold number Strip.index which
  split_ifs <;> omega

def lifts (t : ℕ) (j : ℕ) := P.twice t (here c (number c t) j)

def Window (x : Point) : Prop := ∀ k : Fin 12, k.val < 6 → 1.96466 ≤ x k ∧ x k ≤ 2.095

theorem window (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19)
    (P : PiecesOn a n m x) : Window x := by
  intro k hk
  have r : Pants.Named g c q := n
  have e := m.early _ (r.layout.1 k hk)
  constructor <;> linarith only [sys (rank (name c k.val)),short _ e,P.lengths k hk]

theorem word_root (J : Frames a) {t : ℕ} (ht : t ∈ q) :
    D.root (((P.stems J).tours n).word (circuitOf c t) (P.twice t)) = rank t := by
  let j := circuitOf c t
  have eq : spin j (P.twice t) = P.winding t := by
    funext p
    have b : ¬ j.val < 4 := not_lt.mpr (Transit.quads n _ ht).2.1
    simp only [spin,twice,Strip.base,if_neg b]; omega
  have hg := (layoutFacts m.layout).2.2.2.1 ht
  have tc := (Transit.quads n _ ht).1
  let v := P.quad t ht
  let w := v.atGate (itineraryOf c t)
  have h : route (P.connector.segmentAt j v.turn) (itineraryOf c t) =
      w⁻¹ * D.axis (rank t) ^ v.dir * (w⁻¹)⁻¹ := by
    rw [inv_inv,mul_assoc,show D.axis (rank t)^v.dir * w =
      w * route (P.connector.segmentAt j v.turn) (itineraryOf c t) from v.close J n m hg tc,
      inv_mul_cancel_left]
  rw [(P.stems J).expanded n _ (circuitOf c t).isLt]
  change D.root (route (P.connector.segmentAt j (spin j (P.twice t))) (itineraryOf c t)) = _
  rw [eq,P.active hg tc]
  change D.root (route (P.connector.segmentAt j v.turn) (itineraryOf c t)) = _
  rw [h,D.primitive _ _ _ v.sign]

theorem walk (J : Frames a) (win : Window x) {t : ℕ} (ht : t ∈ q) :
    Nonempty (Walk x (number c t) (P.lifts t) (l (rank t))) := by
  obtain ⟨_,hi,whichEq⟩ := number_spec n ht
  have pin : Pinch x := by
    intro k hk
    constructor <;> linarith only [(win k hk).1,(win k hk).2]
  have pos : Positive x := fun k hk => by linarith only [(win k hk).1]
  let S := P.stems J
  let A := Panels.seven S n P.panels pin
  let R := (P.mirror.flip n).reflection S n
  let H := (S.tours n).periods n m R pos (Development.complete A)
  have valid : Legal c (which (number c t)) (P.twice t) := by rw [whichEq]; exact P.evenTurns ht
  have eq : H.root (which (number c t)) (P.twice t) = rank t := by
    rw [whichEq]
    exact P.word_root J ht
  have v := H.walk _ hi _ valid
  rw [H.period _ (some_edge _ hi) _ valid,H.primitive n hi valid,eq,Nat.cast_one,one_mul] at v
  exact v

#print axioms walk
end Joint.PiecesOn
end
end Klein.Pants.Weave.Paving
