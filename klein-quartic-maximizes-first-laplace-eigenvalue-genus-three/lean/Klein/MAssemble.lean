import MAlign
import MStrands
import HPantsNormal

/-! Assemble the seven base circuits and thirteen individual lifted
itineraries into one normal form. -/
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


abbrev quad (t : ℕ) (ht : t ∈ q) :=
  P.arc t ((layoutFacts m.layout).2.2.2.1 ht) (Transit.quads n t ht).1

def Strips : Prop :=
  ∃ (chart : ℕ → ℝ → ℝ → C.Point) (u : ℕ → ℝ),
    ∀ t, ∀ ht : t ∈ q, ∀ p ∈ itineraryOf c t,
      Nonempty ((P.quad t ht).Sides p (chart p) (u p))

theorem of_strips (J : Frames a) (h : P.Strips) : P.Together := by
  obtain ⟨chart,u,paths⟩ := h
  obtain ⟨k,hk⟩ := Transit.commonTurns J n m P.quad chart u paths
  intro p _ t ht w hw htp hwp
  have s := (layoutFacts m.layout).2.2.2.1
  rw [P.active (s ht) (Transit.quads n t ht).1,P.active (s hw) (Transit.quads n w hw).1]
  exact (hk t ht p htp).trans (hk w hw p hwp).symm

theorem single (h : P.Together) {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) :
    let j := circuitOf c t
    route (P.connector.segmentAt j (CollarChart.exponents q P.common P.winding t)) (slots c j) =
    route (P.connector.segmentAt j (P.arc t ht tc).turn) (slots c j) := by
  intro j
  rw [←P.active ht tc]
  unfold route
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have f : CollarChart.exponents q P.common P.winding t p = P.winding t p := by
    rw [CollarChart.exponents]
    split
    · exact P.aligned h (by assumption) hp
    · rfl
  rw [Connector.segmentAt,Connector.segmentAt,f]

def words (J : Frames a) (h : P.Together) : PantsWords D n m x where
  connector := P.connector
  panels := P.panels
  mirror := P.mirror
  common := P.common
  triangle := P.winding
  classes t ht tc := by
    let v := P.arc t ht tc
    refine ⟨v.dir,v.sign,v.atGate (itineraryOf c t),?_⟩
    rw [P.single h ht tc]
    exact v.close J n m ht tc
  balance := balance_of_incidence n m (P.incidence J)
  positive j := (P.incidence J j _ ((Routing.columns n).2.2 j).1).trans
    ((Routing.columns n).2.2 j).2
  lengths := P.lengths

def fromStrips (J : Frames a) (h : P.Strips) : PantsWords D n m x :=
  P.words J (P.of_strips J h)

#print axioms fromStrips
#print axioms words
end Joint.PiecesOn
end
end Klein.Pants.Weave.Paving
