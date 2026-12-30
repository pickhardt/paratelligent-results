import UDescent
import UCenter

/-! A transition law for the three mirrors transports along any word.
The label follows the same right multiplication as the chamber tables. -/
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

theorem wall_square (n : Fin 3) : (wall n).reduced.mul (wall n).reduced = Mat.id := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;>
    simp only [wall,w0,w1,w2,reduced,reduce,e0,i0,j0,residue_zero,residue_one,if_false,
      Bool.false_eq_true] <;> ext <;> decide

theorem right_wall (r : DeckFrame) {i : Symmetry.G} (h : r.Named i) (n : Fin 3) :
    (r.mul (wall n)).Named (Atlas.reflect false n i) := by
  obtain ⟨k,e⟩ := labelled_element (Atlas.wall n)
  apply named_mul _ _ h (wall_named n k e)
  rw [e,enumeration,enumeration,Atlas.crossing]
  rfl

theorem scalar (p : DeckFrame) (a : p.pos = true)
    (b : p.q.b eta = 0) (c : p.q.c eta = 0) (d : p.q.d eta = 0) :
    (∀ z, p.atZ z = z) ∧ ∃ s : ZMod 7, s ≠ 0 ∧ p.reduced = Mat.scaled s Mat.id := by
  have e : p.q.beta eta = 0 := by
    rw [beta,c,d,show (⟨0,0⟩ : ℂ) = 0 by rfl,mul_zero]
  have r : conj (p.q.alpha eta) = p.q.alpha eta := by
    apply Complex.ext <;> simp [alpha,axis,b,c,d]
  constructor
  · intro z
    simp only [atZ,turn,a,ite_true,Hurwitz.act,upper,lowerRow,e,r,map_zero,zero_mul,zero_add,add_zero]
    rw [mul_comm,mul_div_cancel_right₀ _ (p.q.alpha_ne p.unit)]
  · have h : p.reduced = Mat.scaled (residue p.q.a) Mat.id := by
      rw [reduced,if_pos a,reduce,residue_congr p.q.ib IntegralCubic.zero b,
        residue_congr p.q.ic IntegralCubic.zero c,residue_congr p.q.id IntegralCubic.zero d,residue_zero]
      ext <;> simp [red,Mat.scaled,Mat.id]
    refine ⟨_,?_,h⟩
    have u := p.det
    rw [h,Mat.det_scaled,if_pos a] at u
    exact fun f => by rw [f] at u; norm_num at u; exact (by decide : (0 : ZMod 7) ≠ 1) u

variable {Y : Type} (D : Symmetry.G → ℂ → Y)
def Transitions := ∀ (i : Symmetry.G) (n : Fin 3) (z : ℂ), ‖z‖ < 1 →
    D i ((wall n).atZ z) = D (Atlas.reflect false n i) z

def Carries (p : DeckFrame) := ∀ (r : DeckFrame) (i j : Symmetry.G), r.Named i →
    (r.mul p).Named j → ∀ z : ℂ, ‖z‖ < 1 → D i (p.atZ z) = D j z

theorem back (h : Transitions D) (n : Fin 3) (p : DeckFrame) (q : Carries D ((wall n).mul p)) :
    Carries D p := by
  intro r i j a b z hz
  have e : ((r.mul (wall n)).mul ((wall n).mul p)).Named j := by
    have l : ((r.mul (wall n)).mul ((wall n).mul p)).reduced = (r.mul p).reduced := by
      simp only [mul_reduced,assoc7]
      rw [←assoc7 (wall n).reduced,wall_square,Mat.id_mul]
    rwa [Named,l]
  have t := q _ _ _ (r.right_wall a n) e z hz
  rw [compose _ _ hz,h _ _ _ (p.maps hz),Atlas.reflect_twice] at t
  exact t

theorem initial (p : DeckFrame) (a : p.pos = true)
    (b : p.q.b eta = 0) (c : p.q.c eta = 0) (d : p.q.d eta = 0) : Carries D p := by
  obtain ⟨f,s,hs,e⟩ := p.scalar a b c d
  intro r i j m l z _
  have w : (r.mul p).Named i := by
    obtain ⟨t,ht,v⟩ := m
    exact ⟨_,nz_mul _ _ hs ht,by rw [mul_reduced,e,Mat.mul_scaled,Mat.mul_id,v,Mat.scaled_scaled]⟩
  rw [project_unique w l,f]

theorem transport (h : Transitions D) (p : DeckFrame) : Carries D p := by
  refine descent _ ?_ (back D h) p
  intro r m
  have z : r.atZ 0 = r.q.act 0 := by simp [atZ,turn]
  rw [z] at m
  obtain ⟨c,d,e⟩ := r.q.origin_kind r.unit m
  exact axes _ (initial D) (back D h) r c d e

#print axioms transport
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
