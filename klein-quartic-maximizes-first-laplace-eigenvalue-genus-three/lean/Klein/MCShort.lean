import LCTopology

/-! # Short geodesics carried by a handle

A peripheral geodesic of a one-holed torus has zero homology.
In genus three a simple curve with zero mod-two class would cut
off a one-holed torus. Fricke reduction on that side makes its
boundary longer than any of the nineteen curves in the window.
Only the two-curve argument uses the spectral inequality.
-/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {l : ℕ → ℝ} {i j : ℕ} {lam : ℝ} {a : Cycles l} {W : Weak lam a.Point}

namespace Cycles
variable (q : Cycles l)

theorem simpleOfLength (sys : ∀ n, 3.92932 < l n) (sorted : Monotone l)
    (hi : l i < 2*l 0) : q.surface.simple i := by
  have ordered : ∀ r s, 0 ≤ r → r < s → s < l i → q.path i r ≠ q.path i s := by
    intro r s hr hrs hs eq
    obtain ⟨u,v⟩ := q.toFamily.loops i r s hr hrs hs eq
    have f := u.length sys sorted (by linarith only [hrs])
    have g := v.length sys sorted (by linarith only [hr,hs])
    linarith only [hi,f,g]
  intro r hr s hs eq
  rcases lt_trichotomy r s with h|h|h
  · exact (ordered _ _ hr.1 h hs.2 eq).elim
  · exact h
  · exact (ordered _ _ hs.1 h hr.2 eq.symm).elim

theorem meetOfLengths (sys : ∀ n, 3.92932 < l n) (sorted : Monotone l)
    (hi : l i ≤ 4.55) (hj : l j ≤ 4.55) : q.surface.meet i j ≤ 1 := by
  by_contra! e
  have u := q.simpleOfLength (i:=i) sys sorted (by linarith only [sys 0,hi])
  have v := q.simpleOfLength (i:=j) sys sorted (by linarith only [sys 0,hj])
  obtain ⟨b⟩ := q.bigons i j u v e
  exact exclude_arcs (sys 0).le hi hj (b.data sys sorted)
end Cycles

namespace Division
variable (d : Division a W) (h : Bounds l)
include d h

theorem shortSimple (hi : i < 19) : a.surface.simple i :=
  (d.top.curves h.lower h.sorted).embedded (h.lower 0).le
    (fun _ e => by linarith only [h.short e]) i (List.mem_range.mpr hi)

theorem shortMeet (hi : i < 19) (hj : j < 19) : a.surface.meet i j ≤ 1 :=
  (d.top.curves h.lower h.sorted).small (h.lower 0).le
    (fun _ e => by linarith only [h.short e]) i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)

theorem shortOdd (hi : i < 19) : ¬ ∀ t, a.v i t % 2 = 0 := by
  intro z
  obtain ⟨s⟩ := (d.cuts.laws d.top h.lower h.sorted).separates i (d.shortSimple h hi) z
  obtain ⟨f⟩ := s.torus
  have lo := Forcing.floorTrace.trans_le
    (Circuit.mono (by norm_num) (show 1.9632 ≤ l 0/2 by linarith only [h.lower 0]))
  have small : l i < 4.19 := h.short (List.mem_range.mpr hi)
  have up := (Circuit.mono (by linarith only [h.lower i] : 0 ≤ l i / 6)
    (show l i / 6 ≤ 4.19 / 4 by linarith only [small])).trans Circuit.high
  linarith only [lo,up,f.bound]

theorem shortNonzero (hi : i < 19) : a.v i ≠ 0 := by
  intro z
  exact d.shortOdd h hi (by simp [z])

theorem shortDistinct (gap : 2.617 ≤ lam) (hi : i < 19) (hj : j < 19) (ne : i ≠ j)
    (zero : a.surface.meet i j = 0) : ¬ ∀ t, (a.v i t + a.v j t) % 2 = 0 := by
  intro z
  have cut := (d.cuts.laws d.top h.lower h.sorted).two
    (d.shortSimple h hi) (d.shortSimple h hj) ne zero z
  have lo := Collar.long (cut.trial (Or.inr rfl)) gap
    (by linarith only [h.lower i,h.lower j]) (by norm_num)
  linarith only [lo,h.short (List.mem_range.mpr hi),h.short (List.mem_range.mpr hj)]

#print axioms Cycles.simpleOfLength
#print axioms Cycles.meetOfLengths
#print axioms shortSimple
#print axioms shortMeet
#print axioms shortOdd
#print axioms shortNonzero
#print axioms shortDistinct
end Division
end
end Klein.Primitive.Lifted

