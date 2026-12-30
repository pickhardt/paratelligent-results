import MLocalArcs

/-! Assemble independent one-pant placements into the old simultaneous
normal form. The template lives on all seven circuits. It carries no
transverse return maps, turn variables, conjugators or ordering data. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {n : Primitive.Named g c q} {m : Match C.surface g c q rank} {x : Point}

structure Template (D : Weave.Deck C.surface) where
  reversal : ℤ
  unit : Mark.Sign reversal
  arm : ℕ → ℕ → D.Γ
  arc : ℕ → ℕ → D.Γ
  seam : ℕ → ℕ → D.Γ

theorem signedDir {s e : ℤ} (hs : Mark.Sign s) (he : Mark.Sign e) : Mark.Sign (s*e) := by
  rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> simp [Mark.Sign]

theorem dir_unit (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    {t : ℕ} (ht : t ∈ g) : Mark.Sign (directions n m t) :=
  (show SignedTable C.surface g c rank (directions n m) from
    Classical.choose_spec (signed_table n m)).unit t ht

def Template.connector (T : Template D) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) : Connector D c rank where
  dir p := T.reversal * directions n m p
  sign _ hp := signedDir T.unit (dir_unit n m ((layoutFacts m.layout).2.2.1 hp))
  arm := T.arm
  arc := T.arc
  seam := T.seam

structure DevelopmentOn (a : Anchored D) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  template : Template D
  panels : ∀ j : Fin 7, Panels (template.connector n m) x (Strip.index j)
  mirror : MirrorWords (template.connector n m)
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  place : ∀ t ∈ g, t ∉ c → ∀ k ∈ itineraryOf c t,
    LocalArc a (template.connector n m) t (template.reversal * directions n m t) k

def DevelopmentOn.pieces (L : DevelopmentOn a n m x) : PiecesOn a n m x where
  connector := L.template.connector n m
  reversal := L.template.reversal
  unit := L.template.unit
  oriented _ _ := rfl
  panels := L.panels
  mirror := L.mirror
  lengths := L.lengths
  arc _ ht tc := localTransit n (signedDir L.template.unit (dir_unit n m ht)) (L.place _ ht tc)
  follows _ _ _ := rfl

def DevelopmentOn.normal (L : DevelopmentOn a n m x) (J : Frames a)
    (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    PantsWords D n m x :=
  L.pieces.fromShort J sys short

#print axioms DevelopmentOn.normal
end Joint
end
end Klein.Pants.Weave.Paving

namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

/-- The same quantifiers and forgotten point as MarkedNormalForm. -/
def LocallyPlaced (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Joint.DevelopmentOn C.anchor n m (atlas.C.coord p))

theorem LocallyPlaced.normal (h : LocallyPlaced atlas x C)
    (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    MarkedNormalForm atlas x C := by
  intro g c q n rank m
  obtain ⟨p,hp,⟨z⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨z.normal C.frames sys short⟩⟩

#print axioms LocallyPlaced.normal
end
end Klein.CurveComparison
