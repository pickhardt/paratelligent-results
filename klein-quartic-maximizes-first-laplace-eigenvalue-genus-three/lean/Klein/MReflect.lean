import MGate
import HWordEquiv

/-! # Reflection from individual collars and seams
The geometric input refers only to a continuous map, its action on
intersection homology, and homotopies of individual legs. The induced
deck homomorphism, changes of sheet, and seven circuit equations follow. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {J : Frames a}

def reflectedTurn (c : Mark.L) (j p : ℕ) : ℤ :=
  Rim.fromRaw c j p (Rim.entry c j p + Rim.depart c j p - Rim.correction c j p)

theorem reflectedTurn_eq (n : Primitive.Named g c q) {j p : ℕ}
    (hj : j < 7) (hp : p ∈ slots c j) : reflectedTurn c j p = -Strip.base j := by
  rw [reflectedTurn,Rim.mirrorIndex n hj hp,Rim.fromRaw,sub_self,sub_zero]

structure LocalReflection (J : Frames a) (B : Connector D c rank) where
  R : SurfaceMap a
  H : Coordinates →+ Coordinates
  anti : ∀ v w, form (H v) (H w) = -form v w
  induced : ∀ F : Realizes J R, ∀ v, H (D.ab v) = D.ab (F.ρ v)
  reverse : ∀ p ∈ c, ∃ x : Corner R, Leg J x x (D.axis (rank p)) (D.axis (rank p))⁻¹
  enter : ℕ → ℕ → Corner R
  exitAt : ℕ → ℕ → Corner R
  rim : ∀ j < 7, ∀ p ∈ slots c j,
    Leg J (enter j p) (exitAt j p) (B.arc j p)
      (B.collar j p ^ reflectedTurn c j p * B.arc j p)
  seam : ∀ j < 7, ∀ p ∈ slots c j,
    Leg J (exitAt j p) (enter j (next (slots c j) p)) (B.seam j p) (B.seam j p)

namespace LocalReflection
variable (L : LocalReflection J B)

def flip (n : Primitive.Named g c q) : Flip B := by
  let F := Classical.choice (realize J L.R)
  refine ⟨F.ρ,L.H,L.induced F,L.anti,?_,?_⟩
  · intro p hp
    obtain ⟨x,e⟩ := L.reverse p hp
    exact ⟨(sideLift F x).finalSheet,by rw [←e.transport F,mul_inv_cancel_right]⟩
  · intro j hj
    let w := slots c j
    let A := fun p => (sideLift F (L.enter j p)).finalSheet
    let Z := fun p => (sideLift F (L.exitAt j p)).finalSheet
    refine ⟨fun r => A (r.headD (w.headD 0)),Z,?_,?_,?_⟩
    · change A (w.headD (w.headD 0)) = A (w.headD 0)
      cases w <;> rfl
    · intro b p r h
      have hp : p ∈ slots c j := by rw [h]; simp
      have e := (L.rim j hj p hp).transport F
      rw [reflectedTurn_eq n hj hp] at e
      exact e
    · intro b p r h
      have hp : p ∈ slots c j := by rw [h]; simp
      have e := (L.seam j hj p hp).transport F
      rw [next,suffix _ (((Strip.check n).1 ⟨j,hj⟩).1) b p r h,List.tail_cons] at e
      exact e

def words (n : Primitive.Named g c q) : MirrorWords B := (L.flip n).words

#print axioms flip
#print axioms words
end LocalReflection
end Joint
end
end Klein.Pants.Weave.Paving
