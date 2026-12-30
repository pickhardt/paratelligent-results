import MGPeripheral

/-! # Development in local annular and perpendicular frames -/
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


open Development Box.Spin
variable {B : Connector d c rank}

def itinerary (i : ℕ) := List.range (count i)
def u (x : Point) (i k : ℕ) := x (Box.Tetra.cuff (Box.Tetra.edge i k))
def otherEnd (x : Point) (i k : ℕ) :=
  x (Box.Tetra.cuff (other (Box.Tetra.edge i k) (Box.Tetra.edge i (k+1))))
def stepTurn (x : Point) (i k : ℕ) := halfTurn x i k (fun _ => base (which i))

structure Panels (B : Connector d c rank) (x : Point) (i : ℕ) where
  D : Action d
  incoming : Mark.L → Mat
  outgoing : ℕ → Mat
  start : incoming (itinerary i) = unit
  finish : incoming [] = unit
  seam : ℕ → ℝ
  pos : ∀ k < count i, 0 ≤ seam k
  boundary : ∀ k < count i, Collar D (u x i k) (u x i (k+1)) (otherEnd x i k) (seam k)
  annulus : Steps (itinerary i) (fun k r =>
    PS (mul (incoming (k::r)) (D.R (B.arc (which i) (here c i k))))
      (mul (diagonal (stepTurn x i k)) (outgoing k)))
  perpendicular : Steps (itinerary i) (fun k r =>
    PS (mul (outgoing k) (D.R (B.seam (which i) (here c i k))))
      (mul (boost (seam k)) (incoming r)))
  period : Steps (itinerary i) (fun k r =>
    PS (mul (incoming (k::r)) (D.R (B.collar (which i) (here c i k))))
      (mul (diagonal (stretch x i k)) (incoming (k::r))))

namespace Panels
variable {i : ℕ} (v : Panels B x i)

def sub (B : Connector d c rank) (i k : ℕ) := B.segment (which i) (here c i k)

theorem develop : Propagate v.D v.incoming (before x i v.seam) (sub B i) (itinerary i) := by
  intro b k r h
  rw [sub,Connector.segment]
  refine ((v.D.product _ _).left _).trans ?_
  rw [←assoc]
  refine ((v.annulus b k r h).right _).trans ?_
  rw [assoc,before,chain,assoc]
  exact (v.perpendicular b k r h).left _

theorem start_eq
    (k : Strip.index (which i) = i) :
    PS (v.D.R (B.start (which i))) (run (before x i v.seam) (itinerary i)) := by
  have h := chain_rule _ _ _ _ _ v.finish v.develop
  rw [v.start,mleft] at h
  unfold Connector.start slots
  rw [k]
  simpa only [route,List.map_map,sub,Function.comp_def,itinerary] using h

#print axioms develop
end Panels
end Paving
end
end Klein.Pants.Weave
