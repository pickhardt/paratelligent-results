import MPeriods
import AFrames
import ADrawNeutral
import MFeet

/-! Recover a complete class from lifts of individual pant arcs.
A gauge at p places the pant just before the crossing. The terminal
gauge is defined using the period of the actual primitive. Adjacent
gauges need only put their boundary lines through the same point.
Their difference is computed in Joint.change. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {t : ℕ}

theorem onLift.down (J : Frames a) {i j : ℕ} {r s : ℝ} {g : D.Γ}
    (u : onLift a i r g j s) : C.path i r = C.path j s := by
  have v := J.over g _ (a.coding.plane j s)
  rw [J.act,u] at v
  exact (a.coding.over i r).symm.trans (v.trans (a.coding.over j s))

def gate (_a : Anchored D) (i : ℕ) (e : ℤ) (F : ℕ → D.Γ) (w : Mark.L) :
    Mark.L → D.Γ
  | [] => D.axis i ^ e * F (w.headD 0)
  | p :: _ => F p

def itineraryOf (c : Mark.L) (t : ℕ) := slots c (circuitOf c t)

/-- A list of lifted *pant* charts. Each point test is on the
chosen axis, in the actual covering plane. The terminal chart of
one pant serves as the initial chart of the next. -/
structure Transit (a : Anchored D) (B : Connector D c rank) (t : ℕ) where
  dir : ℤ
  sign : Mark.Sign dir
  frame : ℕ → D.Γ
  time : ℕ → ℝ
  before : ℕ → ℝ
  after : ℕ → ℝ
  incoming : ∀ p ∈ itineraryOf c t,
    onLift a (rank t) (time p) (frame p * B.arm (circuitOf c t) p) (rank p) (before p)
  outgoing : Steps (itineraryOf c t) (fun p r =>
    let j := circuitOf c t
    onLift a (rank t) (time p)
      (gate a (rank t) dir frame (itineraryOf c t) r * (B.segment j p)⁻¹ * B.arm j p)
      (rank p) (after p))

def hand (B : Connector D c rank) (t p : ℕ) := -flow c (circuitOf c t) p * B.dir p

namespace Transit
variable (v : Transit a B t)

def turn (p : ℕ) : ℤ := hand B t p * (laps C (rank p) (v.before p) - laps C (rank p) (v.after p))

def atGate := gate a (rank t) v.dir v.frame (itineraryOf c t)

theorem handed (n : Primitive.Named g c q) {p : ℕ} (h : p ∈ itineraryOf c t) :
    hand B t p * hand B t p = 1 := by
  have f := (Rim.table n (circuitOf c t) p h).2.1
  rcases f with f|f <;> rcases B.sign p (((Strip.check n).1 (circuitOf c t)).2.1 h) with d|d <;>
    simp only [hand,f,d] <;> decide

theorem hit (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (ht : t ∈ g) (tc : t ∉ c) {p : ℕ} (h : p ∈ itineraryOf c t) :
    C.surface.meet (rank t) (rank p) = 1 := by
  have hp := ((Strip.check n).1 (circuitOf c t)).2.1 h
  rw [m.meets t ht p ((layoutFacts m.layout).2.2.1 hp), ← (routeFacts n).2.2 t ht tc p hp]
  rcases (Rim.table n (circuitOf c t) p h).2.1 with f|f <;> rw [f] <;> decide

theorem peripheral (n : Primitive.Named g c q) {p : ℕ} (h : p ∈ itineraryOf c t) :
    let j := circuitOf c t
    B.collar j p ^ v.turn p =
      B.arm j p * D.axis (rank p) ^ (laps C (rank p) (v.before p) -
        laps C (rank p) (v.after p)) * (B.arm j p)⁻¹ := by
  intro j
  rw [Connector.collar,← zpow_mul,conj_zpow,← zpow_mul]
  have d : B.dir p * (-flow c j p * v.turn p) =
      laps C (rank p) (v.before p) - laps C (rank p) (v.after p) := by
    rw [←mul_assoc,mul_comm (B.dir p),turn,←mul_assoc]
    change hand B t p * hand B t p * _ = _
    rw [handed (B:=B) n h,one_mul]
  rw [d]

theorem step (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (ht : t ∈ g) (tc : t ∉ c) :
    Steps (itineraryOf c t) (fun p r => v.atGate r =
      v.atGate (p::r) * B.segmentAt (circuitOf c t) v.turn p) := by
  intro b p r w
  have h : p ∈ itineraryOf c t := by rw [w]; simp
  have u := v.incoming p h
  have z := v.outgoing b p r w
  let j := circuitOf c t
  have e := change (hit n m ht tc h) (u.down J) (z.down J) u z
  change (v.atGate r * (B.segment j p)⁻¹ * B.arm j p) =
    v.frame p * B.arm j p * D.axis (rank p) ^ _ at e
  rw [Connector.segmentAt, v.peripheral n h]
  change v.atGate r = v.frame p * (_ * B.segment j p)
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←e]
  simp only [j,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem close (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (ht : t ∈ g) (tc : t ∉ c) :
    D.axis (rank t) ^ v.dir * v.atGate (itineraryOf c t) =
      v.atGate (itineraryOf c t) * route (B.segmentAt (circuitOf c t) v.turn) (itineraryOf c t) := by
  have aux (w : Mark.L) (h : Steps w (fun p r =>
      v.atGate r = v.atGate (p::r) * B.segmentAt (circuitOf c t) v.turn p)) :
      v.atGate [] = v.atGate w * route (B.segmentAt (circuitOf c t) v.turn) w := by
    induction w with
    | nil => simp [route]
    | cons p r ih => rw [ih h.tail, h.head, rCons, mul_assoc]
  rw [←aux _ (v.step J n m ht tc)]
  have ne : itineraryOf c t ≠ [] := (routeFacts n).2.1 _
  unfold atGate
  cases h : itineraryOf c t with
  | nil => exact (ne h).elim
  | cons => rfl


theorem displacement (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (ht : t ∈ g) (tc : t ∉ c)
    {p : ℕ} (hp : p ∈ itineraryOf c t) :
    (hand B t p : ℝ) * (v.before p - v.after p) = (v.turn p : ℝ) * l (rank p) := by
  obtain ⟨b,r,w⟩ := List.append_of_mem hp
  have h := hit n m ht tc hp
  have u := residue h ((v.incoming p hp).down J)
  have z := residue h ((v.outgoing b p r w).down J)
  rw [turn,Int.cast_mul,Int.cast_sub]
  linear_combination (hand B t p : ℝ) * u - (hand B t p : ℝ) * z

theorem incidence (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (ht : t ∈ g) (tc : t ∉ c)
    {p : ℕ} (hp : p ∈ c) :
    form (D.ab (B.start (circuitOf c t))) (B.side p) =
      form (v.dir • C.v (rank t)) (B.side p) := by
  have e := congrArg D.ab (v.close J n m ht tc)
  rw [D.ab_mul,D.ab_mul (v.atGate _) (route _ _),D.ab_power,
    show D.ab (D.axis (rank t)) = C.v (rank t) from D.axial _,add_comm _ (D.ab (v.atGate _))] at e
  have u := (add_left_cancel e).symm
  rw [Connector.start, ← B.noTwist m _ v.turn p hp _ (((Strip.check n).1 (circuitOf c t)).2.1)]
  exact congrArg (fun z => form z (B.side p)) u

#print axioms displacement
#print axioms incidence
#print axioms close
end Transit
end Joint
end
end Klein.Pants.Weave.Paving
