import HWords

/-! An annulus has a single adjustable integer twist. Place its angular
origin along the first quadrilateral strand and introduce that twist.
The forced equality of turns on both strands then removes angular
coordinates from the statement of the pants normal form. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L}
  {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {B : Connector D c rank} {J : Frames a} {n : Primitive.Named g c q}
  {m : Match C.surface g c q rank} {x : Point}

namespace CollarChart
variable (R : CollarChart) (B : Connector D c rank) (q : Mark.L) (k : Lift)

def calibrated : CollarChart where
  width := R.width
  positive := R.positive
  zeroAt p s := foot C (rank p) (rank (low q p)) (R.height B p s) +
    (B.dir p : ℝ) * s * k p * l (rank p)
  cont p := by
    have h : Continuous (fun s => foot C (rank p) (rank (low q p)) (R.height B p s)) := by
      unfold foot
      exact continuous_const.add ((Collar.continuous_along _ _).comp (R.height_continuous B p))
    exact h.add (by fun_prop)

theorem firstLift (p : ℕ) (hp : p ∈ c) (s : ℝ) :
    (R.calibrated B q k).unwrapped B p (low q p) s = s * k p := by
  rw [unwrapped,div_eq_iff (C.positiveLength _).ne']
  have e : (R.calibrated B q k).height B p s = R.height B p s := rfl
  rw [e,calibrated]
  dsimp only
  rw [add_sub_cancel_left]
  rcases B.sign p hp with h|h <;> rw [h] <;> norm_num

variable {q} (J : Frames a) (n : Primitive.Named g c q) (m : Match C.surface g c q rank)

theorem firstTurns (p : ℕ) (hp : p ∈ c) :
    (((R.calibrated B q k).sleeve B J m).tracks n m).turns (low q p) p = k p := by
  simp [Tracks.turns,Sleeve.tracks,Sleeve.phase,Sleeve.offsetAt,sleeve,R.firstLift B q k p hp]

theorem bothTurns (p : ℕ) (hp : p ∈ c) (t : ℕ) (ht : t ∈ q) (h : cross t p = true) :
    (((R.calibrated B q k).sleeve B J m).tracks n m).turns t p = k p := by
  obtain ⟨_,_,_,_,_,two'⟩ := two n p hp
  rcases two' t ht h with rfl|rfl
  · exact R.firstTurns B k J n m p hp
  · rw [Tracks.matchTurns _ n m hp,R.firstTurns B k J n m p hp]

variable (triangle : ℕ → Lift)

def exponents (q : Mark.L) (k : Lift) (triangle : ℕ → Lift) (t : ℕ) : Lift :=
  if t ∈ q then k else triangle t

theorem word (t : ℕ) (ht : t ∈ g) (tc : t ∉ c) :
    let j := circuitOf c t
    let S := (R.calibrated B q k).marked B J n m triangle
    route (B.segmentAt j ((S.tracks n m).turns t)) (slots c j) =
      route (B.segmentAt j (exponents q k triangle t)) (slots c j) := by
  intro j S
  unfold route
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have h := ((Strip.check n).1 j).2.1 hp
  by_cases z : cross t p = true
  · have e : (S.tracks n m).turns t p = exponents q k triangle t p := by
      dsimp only [S,marked]
      rw [Sleeve.reads,exponents]
      split
      · exact R.bothTurns B k J n m p h t (by assumption) z
      · rfl
    rw [Connector.segmentAt,Connector.segmentAt,e]
  · have f : flow c j p = 0 := Int.natAbs_eq_zero.mp
      (((routeFacts n).2.2 t ht tc p h).trans (if_neg z))
    simp only [Connector.segmentAt,Connector.collar,f,neg_zero,zpow_zero,one_zpow]

#print axioms word
end CollarChart

/-- Base circuits and the signed normal form of each non-cuff.
The class equations involve only deck words. The width of the collars,
the real angular lifts, times and intermediate deck shifts are absent. -/
structure PantsWords (D : Weave.Deck C.surface) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  connector : Connector D c rank
  panels : ∀ j : Fin 7, Panels connector x (Strip.index j)
  mirror : MirrorWords connector
  common : Lift
  triangle : ℕ → Lift
  classes : ∀ t ∈ g, t ∉ c →
    let j := circuitOf c t
    ∃ e : ℤ, Mark.Sign e ∧ ∃ w : D.Γ, D.axis (rank t)^e * w =
      w * route (connector.segmentAt j (CollarChart.exponents q common triangle t)) (slots c j)
  balance : Routing.Balanced connector
  positive : ∀ j : Fin 7, positiveEdge connector j
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))

def PantsWords.toWordPlan (P : PantsWords D n m x) (J : Frames a)
    (R : CollarChart) : WordPlan J n m x where
  connector := P.connector
  panels := P.panels
  mirror := P.mirror
  collars := R.calibrated P.connector q P.common
  triangle := P.triangle
  classes t ht tc := by
    obtain ⟨e,he,w,eq⟩ := P.classes t ht tc
    refine ⟨⟨e,he,w,?_⟩⟩
    exact eq.trans (congrArg (w * ·)
      (R.word P.connector P.common J n m P.triangle t ht tc).symm)
  balance := P.balance
  positive := P.positive
  lengths := P.lengths

/-- The construction works with any positive widths. Embeddedness is
unnecessary for the projected coordinates of the transverse geodesics. -/
def PantsWords.plan (P : PantsWords D n m x) (J : Frames a) (width : ℕ → ℝ)
    (positive : ∀ p, 0 < width p) : Plan a n m x :=
  (P.toWordPlan J ⟨width,positive,fun _ _ => 0,fun _ => continuous_const⟩).plan

#print axioms PantsWords.plan
end
end Klein.Pants.Weave.Paving

namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

def MarkedNormalForm (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (PantsWords C.deck n m (atlas.C.coord p))

theorem MarkedNormalForm.marked (h : MarkedNormalForm atlas x C) : Marked atlas x C := by
  intro g c q n rank m
  obtain ⟨p,hp,⟨v⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨v.plan C.frames (fun _ => 1/100) (fun _ => by norm_num)⟩⟩

#print axioms MarkedNormalForm.marked
end
end Klein.CurveComparison
