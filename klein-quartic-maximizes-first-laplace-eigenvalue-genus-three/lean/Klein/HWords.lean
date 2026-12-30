import HTurns
import HTiling
import HReflect
import ACurves

/-! Reconstruct the marked cutting diagram from framed pants, the
free homotopy classes of the curves and the image of the seven base
circuits under reflection. No angular lift, time along a crossing
geodesic, intermediate sheet, or sign of an actual crossing is supplied. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L}
  {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {t : ℕ}
  {J : Frames a} {n : Primitive.Named g c q} {m : Match C.surface g c q rank}
  {x : Point}

def positiveEdge (B : Connector D c rank) (j : Fin 7) : Prop :=
  form (D.ab (B.start j)) (B.side (name c (Routing.witness j))) = 1

theorem Traverse.readSign (v : Traverse B T a.coding (circuitOf c t) t)
    (n : Primitive.Named g c q) (m : Match C.surface g c q rank) (ht : t ∈ g)
    (tc : t ∉ c) (h : positiveEdge B (circuitOf c t)) : v.AtOne := by
  let j := circuitOf c t
  let p := name c (Routing.witness j)
  have cp := (Routing.columns n).2.2 j
  have count : (C.toFamily.pairs (rank t) (rank p)).card = 1 :=
    (Traverse.multiplicity n m ht tc _ cp.1).trans (by rw [cp.2];rfl)
  have e : form (D.ab (route (B.segment j) (slots c j))) (B.side p) = 1 := h
  rw [←B.noTwist m j (T.turns t) p cp.1 _ (((Strip.check n).1 j).2.1),
    v.homology ((routeFacts n).2.1 j),v.pair] at e
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp count
  rw [hw,Finset.sum_singleton] at e
  change ∀ u ∈ C.toFamily.pairs (rank t) (rank p), _ = _
  rw [hw]
  exact fun u hu => (Finset.mem_singleton.mp hu).symm ▸ e

structure WordPlan (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  connector : Connector D c rank
  panels : ∀ j : Fin 7, Panels connector x (Strip.index j)
  mirror : MirrorWords connector
  collars : CollarChart
  triangle : ℕ → Lift
  classes : ∀ t ∈ g, t ∉ c → Nonempty (Reading connector
    ((collars.marked connector J n m triangle).tracks n m) (circuitOf c t) t)
  balance : Routing.Balanced connector
  positive : ∀ j : Fin 7, positiveEdge connector j
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))

namespace WordPlan
variable (P : WordPlan J n m x)

def walks : Traversals P.connector ((P.collars.marked P.connector J n m P.triangle).tracks n m) a.coding g :=
  fun t ht tc => (Classical.choice (P.classes t ht tc)).traverse J
    (((Strip.check n).1 (circuitOf c t)).1) ((routeFacts n).2.1 (circuitOf c t))

def plan : Plan a n m x where
  connector := P.connector
  panels := P.panels
  flip := P.mirror.flip n
  sleeve := P.collars.marked P.connector J n m P.triangle
  walk := P.walks
  balance := P.balance
  signs j := (P.walks _ (repFacts n j).1 (repFacts n j).2.1).readSign n m
    (repFacts n j).1 (repFacts n j).2.1 (P.positive _)
  lengths := P.lengths

#print axioms plan
end WordPlan
end
end Klein.Pants.Weave.Paving

namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

def MarkedWords (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (WordPlan C.frames n m (atlas.C.coord p))

theorem MarkedWords.marked (h : MarkedWords atlas x C) : Marked atlas x C := by
  intro g c q n rank m
  obtain ⟨p,hp,⟨v⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨v.plan⟩⟩

#print axioms MarkedWords.marked
end
end Klein.CurveComparison
