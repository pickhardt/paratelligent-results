import MGWinding

/-! # Comparing paths piece by piece

A witness at a vertex of the itinerary is a deck change between
two lifts of that vertex. Adjacent vertices use the same witness,
so the transition equations telescope. -/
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

variable {G : Type} [Group G]
theorem acrossWord (w : Mark.L) (f h : ℕ → G) (v : Mark.L → G)
    (s : Steps w (fun p r => f p * v r = v (p::r) * h p)) :
    route f w * v [] = v w * route h w := by
  induction w with
  | nil => simp [route]
  | cons i r ih =>
    rw [rCons,rCons,mul_assoc,ih s.tail,←mul_assoc,s.head,mul_assoc]

variable {B : Connector d c rank}

structure Stitch (B : Connector d c rank) (j : ℕ) (k : Lift) (u v : ℕ → d.Γ) where
  left : Mark.L → d.Γ
  middle : ℕ → d.Γ
  cyclic : left (slots c j) = left []
  annulus : Steps (slots c j) (fun p r =>
    u p * middle p = left (p::r) * (B.collar j p ^ k p * B.arc j p))
  pant : Steps (slots c j) (fun p r => v p * left r = middle p * B.seam j p)

namespace Stitch
variable {j : ℕ} {k : Lift} {u v : ℕ → d.Γ} (s : Stitch B j k u v)
theorem compareStep : Steps (slots c j) (fun p r =>
    u p * v p * s.left r = s.left (p::r) * B.segmentAt j k p) := by
  intro b p r h
  rw [mul_assoc,s.pant b p r h,←mul_assoc,s.annulus b p r h]
  simp only [Connector.segmentAt,Connector.segment,mul_assoc]

theorem compare :
    route (fun p => u p * v p) (slots c j) =
      s.left [] * route (B.segmentAt j k) (slots c j) * (s.left [])⁻¹ := by
  have t := acrossWord (slots c j) (fun p => u p * v p) (B.segmentAt j k) _ s.compareStep
  rw [s.cyclic] at t
  rw [←t,mul_assoc,mul_inv_cancel,mul_one]

#print axioms compare
end Stitch
end Paving
end
end Klein.Pants.Weave
