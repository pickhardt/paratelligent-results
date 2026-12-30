import USigned
import UEquiv

/-! The label is the projective reduction of the arithmetic frame.
Two frames with the same label act identically modulo the principal subgroup. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz
namespace DeckFrame
variable (p r : DeckFrame)

def reduced : Mat := if p.pos then p.q.reduce else p.q.reduce.mul K7

def Named (i : Symmetry.G) := ∃ c : ZMod 7, c ≠ 0 ∧ p.reduced = Mat.scaled c (rep i)

theorem det : p.reduced.det = if p.pos then 1 else -1 := by
  unfold reduced
  split <;> simp [Mat.det_mul,reduce_det _ p.unit,K7_det]

theorem label_exists : ∃ i, p.Named i := by
  apply project_name
  rw [Mat.good,p.det]
  split <;> decide

theorem sign {i : Symmetry.G} (h : p.Named i) : (item i).sign = p.pos := by
  obtain ⟨c,n,e⟩ := h
  exact project_sign n e p.pos p.det

theorem assoc7 (u v w : Mat) : (u.mul v).mul w = u.mul (v.mul w) := by
  ext <;> simp only [Mat.mul] <;> ring

theorem mul_reduced : (p.mul r).reduced = p.reduced.mul r.reduced := by
  simp only [reduced,mul,reduce_mul]
  cases p.pos <;> cases r.pos <;>
    simp [twist,reduce_flip,assoc7,K7_sq,Mat.mul_id]

theorem named_mul {i j k : Symmetry.G} (a : p.Named i) (b : r.Named j)
    (e : (item i).times (item j) = item k) : (p.mul r).Named k := by
  rw [Named,mul_reduced]
  exact project_mul a b e

theorem cancelK {x y : Mat} {c : ZMod 7}
    (e : x.mul K7 = Mat.scaled c (y.mul K7)) : x = Mat.scaled c y := by
  have f := congrArg (fun m => Mat.mul m K7) e
  simpa only [Mat.scaled_mul,assoc7,K7_sq,Mat.mul_id] using f

theorem equivalent {i : Symmetry.G} (hp : p.Named i) (hr : r.Named i)
    {z : ℂ} (hz : ‖z‖ < 1) : Related gamma (p.atZ z) (r.atZ z) := by
  have s : r.pos = p.pos := (r.sign hr).symm.trans (p.sign hp)
  obtain ⟨v,n,u⟩ := hp
  obtain ⟨w,m,t⟩ := hr
  have k := nz_mul _ _ m (nz_inv n)
  have e : r.reduced = Mat.scaled (w * finv v) p.reduced := by
    rw [t,u,Mat.scaled_scaled,mul_assoc,inverse v n,mul_one]
  rw [atZ,atZ,s]
  apply Hurwitz.compare _ _ r.unit p.unit _ (by rwa [norm_turn])
  refine ⟨_,k,?_⟩
  rw [reduced,reduced,s] at e
  split at e
  · exact e
  · exact cancelK e

theorem normal {x y : ℂ} (hx : ‖x‖<1) (h : Related gamma x y) :
    Related gamma (p.atZ x) (p.atZ y) := by
  apply normal_act _ p.unit (by rwa [norm_turn])
  cases p.pos
  · exact normal_flip h
  · exact h

#print axioms equivalent
#print axioms named_mul
#print axioms normal
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
