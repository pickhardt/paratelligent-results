import UCompose
import UProject
import UOrbit
import UTriangleDef

/-! The extended arithmetic action includes reflection in the imaginary axis. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz

structure DeckFrame where
  q : Hurwitz
  unit : q.nrd eta = 1
  pos : Bool

namespace DeckFrame
variable (p r : DeckFrame)

def turn (b : Bool) (z : ℂ) : ℂ := if b then z else -conj z
def twist (b : Bool) (a : Hurwitz) := if b then a else a.flip
def atZ (z : ℂ) := p.q.act (turn p.pos z)

theorem norm_turn (b : Bool) (z : ℂ) : ‖turn b z‖ = ‖z‖ := by
  cases b <;> simp [turn]

theorem maps {z : ℂ} (h : ‖z‖ < 1) : ‖p.atZ z‖ < 1 :=
  p.q.maps p.unit (by rwa [norm_turn])

theorem turn_act (b : Bool) (a : Hurwitz) (z : ℂ) :
    (twist b a).act (turn b z) = turn b (a.act z) := by
  cases b
  · exact a.act_flip z
  · rfl

theorem twist_norm (b : Bool) (a : Hurwitz) :
    (twist b a).nrd eta = a.nrd eta := by cases b <;> simp [twist,flip_nrd]

def mul : DeckFrame where
  q := p.q.mul (twist p.pos r.q)
  unit := by rw [mul_nrd,twist_norm,p.unit,r.unit,one_mul]
  pos := if p.pos then r.pos else !r.pos

theorem compose {z : ℂ} (hz : ‖z‖<1) :
    (p.mul r).atZ z = p.atZ (r.atZ z) := by
  have e : turn (p.mul r).pos z = turn p.pos (turn r.pos z) := by
    simp only [mul]
    cases p.pos <;> cases r.pos <;> simp [turn]
  rw [atZ,e]
  change (p.q.mul (twist p.pos r.q)).act _ = _
  rw [act_mul _ _ (by rw [twist_norm,r.unit]) (by rwa [norm_turn,norm_turn]),turn_act]
  rfl

def inv : DeckFrame where
  q := twist p.pos p.q.adj
  unit := by rw [twist_norm,adj_nrd,p.unit]
  pos := p.pos

theorem reverse {z : ℂ} (hz : ‖z‖<1) : p.inv.atZ (p.atZ z) = z := by
  change (twist p.pos p.q.adj).act (turn p.pos (p.q.act (turn p.pos z))) = z
  rw [turn_act,act_adj _ p.unit (by rwa [norm_turn])]
  cases p.pos <;> simp [turn]

def id : DeckFrame := ⟨e0,e0_unit,true⟩
def w0 : DeckFrame := ⟨j0,j0_unit,false⟩
def w1 : DeckFrame := ⟨i0,i0_unit,false⟩
def w2 : DeckFrame := ⟨e0,e0_unit,false⟩

theorem id_apply (z : ℂ) : id.atZ z = z := e0_act z
theorem wall0 (z : ℂ) : w0.atZ z = Hurwitz.side z := rfl
theorem wall1 (z : ℂ) : w1.atZ z = conj z := by simp [w1,atZ,turn,i0_act]
theorem wall2 (z : ℂ) : w2.atZ z = -conj z := e0_act _

def motion : Motion :=
  let f := (p.q.represented split_place p.unit).choose
  if p.pos then f else ⟨f.origin,-f.phase,f.inside,by rw [norm_neg,f.unit]⟩

theorem motion_act (z : ℂ) : p.motion.atZ (direct p.pos z) = p.atZ z := by
  let f := (p.q.represented split_place p.unit).choose
  have e : p.q.Represents eta f := (p.q.represented split_place p.unit).choose_spec
  rw [atZ,p.q.eval e]
  unfold motion
  cases p.pos <;> simp [direct_value,turn,Motion.atZ,f]

#print axioms reverse
#print axioms motion_act
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
