import MQuotient
import MTrivialize
import MReturn

/-! No covering-map hypothesis is needed. The topology here is exactly
the quotient topology of the chosen plane, without any identification
with a separately supplied topology on the same point set. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

theorem deck_free (J : Frames a) (x : Sky) : Function.Injective (fun g => move J g x) := by
  intro g h eq
  have e : (J.T g).L x.val = (J.T h).L x.val := congrArg Subtype.val eq
  rw [J.act,J.act] at e
  exact a.identify.injective (a.free _ x.property e)

theorem deck_cover (J : Frames a) :
    letI := quotient a
    IsCoveringMap (down a) := by
  letI := quotient a
  refine RelativeLift.covering (move J) (move_cont J)
    (fun x => Subtype.ext (J.one _)) (move_mul J) (down_move J)
    (deck_free J) (fun e => orbit J e) ?_ ?_ (open_down J) (neighborhoods_all a)
  · exact fun x => ⟨⟨a.coding.sectionPt x,a.coding.normalized x⟩,a.coding.sectionProj x⟩
  · exact continuous_coinduced_rng

def Sliding (J : Frames a) (B : Connector D c rank) (t : ℕ) (e : ℤ) (k : ℕ) : Prop :=
  letI := quotient a
  SlideAt J B t e k

theorem Sliding.place {J : Frames a} {t k : ℕ} {e : ℤ}
    (h : Sliding J B t e k) : LocalArc a B t e k := by
  letI := quotient a
  exact SlideAt.place (J := J) h (deck_cover J)

#print axioms deck_cover
#print axioms Sliding.place
end Joint
end
end Klein.Pants.Weave.Paving
