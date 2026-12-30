import HPantsNormal

/-! The reverse reduction. The normal form has precisely the same
existence content as the original system of lifted cutting diagrams. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L}
  {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {B : Connector D c rank} {T : Tracks C.surface c q rank}
  {n : Primitive.Named g c q} {m : Match C.surface g c q rank} {x : Point}

def Flip.words (v : Flip B) : MirrorWords B where
  reflect := v.reflect
  H := v.H
  induced := v.induced
  anti := v.anti
  cuff := v.cuff
  image j hj := by
    have e : v.reflect (route (B.segment j) (slots c j)) =
        route (fun p => v.reflect (B.arc j p) * v.reflect (B.seam j p)) (slots c j) := by
      simp only [route,map_list_prod,List.map_map,Function.comp_def,Connector.segment,map_mul]
    refine ⟨(v.turn j hj).left [],?_⟩
    rw [Connector.start,e,(v.turn j hj).compare,inv_mul_cancel_right]

theorem Traverse.freeClass {z : Coding D} {t j : ℕ} (a : Traverse B T z j t)
    (h : slots c j ≠ []) : ∃ k : D.Γ, D.axis (rank t)^a.dir * k =
      k * route (B.segmentAt j (T.turns t)) (slots c j) := by
  let v := a.flight h
  let w := slots c j
  let u := clock T j t v.finish w
  let k := z.sheet (rank t) u * v.left []
  have f := Flight.fold _ _ _ _ _ z v.step
  have e : z.sheet (rank t) v.finish = D.axis (rank t)^a.dir * z.sheet (rank t) u :=
    (congrArg (z.sheet (rank t)) (a.backTime h)).trans (z.signed _ _ _ a.sign)
  change (z.sheet (rank t) u)⁻¹ * z.sheet (rank t) v.finish * v.left [] =
    v.left (slots c j) * route (B.segmentAt j (T.turns t)) (slots c j) at f
  rw [v.closed,e] at f
  have r : D.axis (rank t)^a.dir * k = k * route (B.segmentAt j (T.turns t)) (slots c j) := by
    have z' := congrArg ((z.sheet (rank t) u)*·) f
    dsimp only at z'
    simp only [← mul_assoc,mul_inv_cancel,one_mul] at z'
    simpa only [k,mul_assoc] using z'
  exact ⟨k,r⟩

namespace Tracks
variable (T : Tracks C.surface c q rank)
def common (p : ℕ) := T.turns (low q p) p

theorem reducedWord (B : Connector D c rank) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (t : ℕ) (ht : t ∈ g) (tc : t ∉ c) :
    let j := circuitOf c t
    route (B.segmentAt j (T.turns t)) (slots c j) =
      route (B.segmentAt j (CollarChart.exponents q T.common T.turns t)) (slots c j) := by
  intro j
  unfold route
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have h := ((Strip.check n).1 j).2.1 hp
  by_cases z : cross t p = true
  · have e : T.turns t p = CollarChart.exponents q T.common T.turns t p := by
      rw [CollarChart.exponents]
      split
      · rename_i tq
        obtain ⟨_,_,_,_,_,two'⟩ := two n p h
        rcases two' t tq z with rfl|rfl
        · rfl
        · exact T.matchTurns n m h
      · rfl
    rw [Connector.segmentAt,Connector.segmentAt,e]
  · have f : flow c j p = 0 := Int.natAbs_eq_zero.mp
      (((routeFacts n).2.2 t ht tc p h).trans (if_neg z))
    simp only [Connector.segmentAt,Connector.collar,f,neg_zero,zpow_zero,one_zpow]
end Tracks

def Plan.words (P : Plan a n m x) : PantsWords D n m x where
  connector := P.connector
  panels := P.panels
  mirror := P.flip.words
  common := (P.sleeve.tracks n m).common
  triangle := (P.sleeve.tracks n m).turns
  classes t ht tc := by
    let v := P.walk t ht tc
    obtain ⟨w,e⟩ := v.freeClass ((routeFacts n).2.1 (circuitOf c t))
    exact ⟨v.dir,v.sign,w,e.trans (congrArg (w * ·)
      ((P.sleeve.tracks n m).reducedWord P.connector n m t ht tc))⟩
  balance := P.balance
  positive j := by
    let F := repFacts n j
    let v := P.walk _ F.1 F.2.1
    have h := v.directedOf n m F.1 F.2.1 P.balance (P.signs j)
    rw [←F.2.2]
    have c' := (Routing.columns n).2.2 (circuitOf c (representative n j))
    exact (v.read n m F.1 F.2.1 rfl h _ c'.1).trans c'.2
  lengths := P.lengths

#print axioms Plan.words
end
end Klein.Pants.Weave.Paving

namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

theorem marked_iff_normalForm : Marked atlas x C ↔ MarkedNormalForm atlas x C := by
  refine ⟨?_,MarkedNormalForm.marked⟩
  intro h g c q n rank m
  obtain ⟨p,hp,⟨v⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨v.words⟩⟩

#print axioms marked_iff_normalForm
end
end Klein.CurveComparison
