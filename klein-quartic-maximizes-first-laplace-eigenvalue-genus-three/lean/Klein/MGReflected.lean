import MGCompare

/-! # Reflection on the topological double

The orientation reversing map takes a peripheral loop
to its inverse up to free homotopy. Its effect on an annulus
changes a positive half-turn to a negative one. On an ordinary
seam there is no correction. -/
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

variable {B : Connector d c rank}

structure Flip (B : Connector d c rank) where
  reflect : d.Γ →* d.Γ
  H : Coordinates →+ Coordinates
  induced : ∀ v, H (d.ab v) = d.ab (reflect v)
  anti : ∀ v w, form (H v) (H w) = -form v w
  cuff : ∀ p ∈ c, ∃ u : d.Γ, reflect (d.axis (rank p)) =
    u * (d.axis (rank p))⁻¹ * u⁻¹
  turn : ∀ j < 7, Stitch B j (fun _ => -base j)
    (fun p => reflect (B.arc j p)) (fun p => reflect (B.seam j p))

namespace Flip
variable (v : Flip B)

theorem cuff_reverse (p : ℕ) (hp : p ∈ c) :
    v.H (B.side p) = - B.side p := by
  obtain ⟨u,h⟩ := v.cuff p hp
  have e : d.ab (d.axis (rank p)) = a.v (rank p) := d.axial _
  rw [Connector.side,←e,map_zsmul,v.induced,h,d.ab_conj,Deck.ab,Deck.ab]
  simp

theorem mirror (j : ℕ) (hj : j < 7) :
    v.H (d.ab (B.start j)) = d.ab (route (B.segmentAt j (fun _ => -base j)) (slots c j)) := by
  rw [v.induced, Connector.start]
  have e : v.reflect (route (B.segment j) (slots c j)) =
      route (fun p => v.reflect (B.arc j p) * v.reflect (B.seam j p)) (slots c j) := by
    simp only [route,map_list_prod,List.map_map,Function.comp_def,Connector.segment,map_mul]
  rw [e,(v.turn j hj).compare,d.ab_conj]

def reflection (A : B.Stems) (named : Primitive.Named g c q) :
    (A.tours named).Reflection where
  action := v.H
  anti := v.anti
  cuffs := v.cuff_reverse
  base_tours j hj := by
    rw [A.expanded named j hj]
    have h : spin j (fun _ => -base j) = fun _ => -base j := by
      funext p
      simp only [spin]
      omega
    rw [h]
    exact v.mirror j hj

#print axioms reflection
end Flip
end Paving
end
end Klein.Pants.Weave
