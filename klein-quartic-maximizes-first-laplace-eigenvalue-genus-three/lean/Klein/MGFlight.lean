import MGReturn
import MGCoding
import MGLanes
/-! # Local endpoint identifications suffice to read the global free homotopy class

The two charts at each seam carry independent gauges. Multiplication
cancels the intermediate gauges. Only the initial one remains, giving
the conjugator after a return to the initial point. The displacement bound
forces this return to traverse precisely one signed period. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}

open Primitive.Lifted
variable {C : Cycles l} {D : Weave.Deck C.surface}

variable {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

def startEnd (c : Mark.L) (j p : ℕ) := if 0 < flow c j p then (0:ℝ) else 1
def entrance (T : Tracks a c q rank) (j t p : ℕ) := T.time p t (startEnd c j p)
def exitTime (T : Tracks a c q rank) (j t p : ℕ) := T.time p t (1-startEnd c j p)
def clock (T : Tracks a c q rank) (j t : ℕ) (finish : ℝ) : Mark.L → ℝ
 | [] => finish
 | p::_ => entrance T j t p

structure Flight (B : Connector D c rank) (T : Tracks C.surface c q rank)
    (z : Coding D) (j t : ℕ) where
  finish : ℝ
  same : C.path (rank t) (clock T j t finish (slots c j)) = C.path (rank t) finish
  elapsed : 0 < |finish-clock T j t finish (slots c j)| ∧
    |finish-clock T j t finish (slots c j)| < 2*l (rank t)
  left : Mark.L → D.Γ
  mid : ℕ → D.Γ
  closed : left (slots c j) = left []
  annulus : Steps (slots c j) (fun p r =>
    z.change (rank t) (entrance T j t p) (exitTime T j t p) * mid p =
      left (p::r) * (B.collar j p ^ T.turns t p * B.arc j p))
  pant : Steps (slots c j) (fun p r =>
    z.change (rank t) (exitTime T j t p) (clock T j t finish r) * left r =
      mid p * B.seam j p)

namespace Flight
variable (v : Flight B T z j t)
theorem step : Steps (slots c j) (fun p r =>
   z.change (rank t) (clock T j t v.finish (p::r)) (clock T j t v.finish r) * v.left r =
      v.left (p::r) * B.segmentAt j (T.turns t) p) := by
  intro b p r h
  rw [clock,← z.meet _ _ (exitTime T j t p),mul_assoc,v.pant b p r h,← mul_assoc,v.annulus b p r h]
  simp only [Connector.segmentAt,Connector.segment,mul_assoc]

theorem fold (w : Mark.L) (f : ℕ → D.Γ) (i : ℕ) (clock : Mark.L → ℝ) (v : Mark.L → D.Γ) (z : Coding D)
    (s : Steps w (fun p r => z.change i (clock (p::r)) (clock r) * v r = v (p::r)*f p)) :
    z.change i (clock w) (clock []) * v [] = v w * route f w := by
  induction w with
  | nil => simp [Coding.change,route]
  | cons p r ih => rw [← z.meet _ _ (clock r),mul_assoc,ih s.tail,← mul_assoc,s.head,mul_assoc,rCons]

include v in
theorem reading (sys : ∀ i, 3.92932 < l i) (short : l (rank t) < 4.19) : ∃ u : D.Γ, ∃ e, Mark.Sign e ∧
    route (B.segmentAt j (T.turns t)) (slots c j) = u * D.axis (rank t)^e * u⁻¹ := by
  let w := slots c j
  let u := clock T j t v.finish w
  let m := z.sheet (rank t) u * v.left []
  have h := fold _ _ _ _ _ z v.step
  obtain ⟨sg,he,period⟩ := Returns.signed C sys (rank t) short _ _ v.elapsed v.same
  have e : z.sheet (rank t) v.finish = D.axis (rank t)^sg * z.sheet (rank t) u :=
    (congrArg (z.sheet (rank t)) period).trans (z.signed _ _ _ he)
  change (z.sheet (rank t) u)⁻¹ * z.sheet (rank t) v.finish * v.left [] =
    v.left (slots c j) * route (B.segmentAt j (T.turns t)) (slots c j) at h
  rw [v.closed,e] at h
  have k : D.axis (rank t)^sg * m = m * route (B.segmentAt j (T.turns t)) (slots c j) := by
    have z' := congrArg ((z.sheet (rank t) u)*·) h
    dsimp only at z'
    simp only [← mul_assoc,mul_inv_cancel,one_mul] at z'
    simpa only [m,mul_assoc] using z'
  refine ⟨m⁻¹,sg,he,?_⟩
  rw [inv_inv,mul_assoc,k,inv_mul_cancel_left]

#print axioms reading
end Flight
end Paving
end
end Klein.Pants.Weave
