import MWEnergy
/-! The three paths need not have a common point. Each meeting gives
both ordered terms. Sum first, then apply Rayleigh once. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {C : Family l}

variable {lam : ℝ} {W : Primitive.Weak lam C.Point} {A : Area W}

structure Triangle (C : Family l) (i j k : ℕ) where
  ij : Hit C i j k
  ik : Hit C i k j
  jk : Hit C j k i

namespace Triangle
variable {i j k : ℕ} (w : Triangle C i j k)
variable (D : Pairing A) (B : Local (C:=C) A) (green : Green A D B)
    (gap : G ≤ lam) (a : i < j) (b : j < k) (hi : l i/2 ∈ box) (hj : l j/2 ∈ box) (hk : l k/2 ∈ box)
include w green gap a b hi hj hk

theorem spectral :
    diagTerm*(l i+l j+l k) + 2*pair J (l i/2) (l j/2) (l k/2) ≤ mass^2/(8*π)*(l i+l j+l k)^2 := by
  letI := A.measurable
  letI := A.finite
  have p := one_law D B green i hi
  obtain ⟨fi,mi⟩ := single_int B hi profile regP
  have q := one_law D B green j hj
  obtain ⟨fj,mj⟩ := single_int B hj profile regP
  have s := one_law D B green k hk
  obtain ⟨fk,mk⟩ := single_int B hk profile regP
  have bound := D.upper gap (D.add (D.add p q) s) ((fi.add'' fj).add'' fk) (l i+l j+l k) (by
    rw [integral_add (fi.add'' fj) fk,integral_add fi fj,mi,mj,mk]
    change mass*l i+mass*l j+mass*l k=_
    ring)
  rw [D.expand p q s] at bound
  have ii := self_bound B hi (p.2 _ p.1).1
  have jj := self_bound B hj (q.2 _ q.1).1
  have kk := self_bound B hk (s.2 _ s.1).1
  have ij := w.ij.off_bound B a.ne ⟨hk,hi,hj⟩ (q.2 _ p.1).1
  have ji := w.ij.reverse.off_bound B a.ne.symm ⟨hk,hj,hi⟩ (p.2 _ q.1).1
  have ik := w.ik.off_bound B (a.trans b).ne ⟨hj,hi,hk⟩ (s.2 _ p.1).1
  have ki := w.ik.reverse.off_bound B (a.trans b).ne.symm ⟨hj,hk,hi⟩ (p.2 _ s.1).1
  have jk := w.jk.off_bound B b.ne ⟨hi,hj,hk⟩ (s.2 _ q.1).1
  have kj := w.jk.reverse.off_bound B b.ne.symm ⟨hi,hk,hj⟩ (q.2 _ s.1).1
  rw [Torus.swap (l k/2) (l j/2) (l i/2)] at ji
  rw [Torus.swap (l j/2) (l k/2) (l i/2)] at ki
  rw [Torus.swap (l i/2) (l k/2) (l j/2)] at kj
  unfold ip at bound
  unfold pair
  linarith only [bound,ii,jj,kk,ij,ji,ik,ki,jk,kj]

theorem lower : 12.27 < l i+l j+l k := by
  by_contra! hu
  have lo : 3*3.9264 ≤ l i+l j+l k := by linarith only [hi.1,hj.1,hk.1]
  have h := estimate hi hj hk
  rw [show (l i/2+l j/2+l k/2)/3 = (l i+l j+l k)/6 by ring] at h
  linarith only [w.spectral D B green gap a b hi hj hk,h,obstruction lo hu]
#print axioms lower
end Triangle

end Window
end
end Klein.Spline.Deck.Patches
