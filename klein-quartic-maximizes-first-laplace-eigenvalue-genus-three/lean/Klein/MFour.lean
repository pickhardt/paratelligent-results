import MBudget

/-! Use both cyclic splittings of a quadrilateral into two pairs of
seams. The other two translations in each splitting are unrestricted. -/
namespace Klein.CuffCost
open Box Box.Spin Box.Tetra Pants Pants.Weave Pants.Weave.Development Real
open Pants.Weave.Paving.Joint.PiecesOn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6600000
set_option maxRecDepth 42000

variable {x : Point} {i : ℕ} {r : ℕ → ℤ} {L : ℝ}

theorem opposite (W : Walk x i r L) (win : Window x) (hi : 12 ≤ i)
    (pos : 0 ≤ L) (short : L < 4.19) :
    let w := fun j => halfTurn x i j r
    let h := widthAt x i
    |w 0| + |w 2| < h 0 + h 2 ∧ |w 1| + |w 3| < h 1 + h 3 := by
  intro w h
  let s := fun j => |W.seam j|
  have count4 : count i = 4 := if_neg (not_lt.mpr hi)
  have hp : Positive x := fun k hk => by linarith only [(win k hk).1]
  have hc (k) : 1.96466 ≤ h k ∧ h k ≤ 2.095 := win _ (Nat.mod_lt _ (by decide : 0 < 6))
  have seam (k : ℕ) (hk : k < 4) : Seam (h k) (s k) ∧ Seam (h (k+1)) (s k) :=
    both W win k (by omega)
  have next (k : ℕ) (hk : k < 4) :
      hexagon (seamCosine i k x) = Development.boost (s k) := by
    have e : cosh (W.seam k) = seamCosine i k x := by
      unfold seamCosine
      refine (eq_div_iff ?_).mpr (W.hex k (by omega))
      have p (t : ℕ) : 0 < sinh (x (cuff t)) := sinh_pos_iff.mpr (hp _ (Nat.mod_lt _ (by decide)))
      exact (mul_pos (p _) (p _)).ne'
    rw [same _ (abs_nonneg _),show cosh (s k) = _ from cosh_abs (W.seam k),e]
  have first : h 4 = h 0 := by
    simp only [h,widthAt,Box.Tetra.edge,count4,show 4%4 = 0 by decide,show 0%4 = 0 by decide]
  have prev : Seam (h 0) (s 3) := first ▸ (show Seam (h 4) (s 3) from (seam 3 (by decide)).2)
  have F0 : AtCuff (h 0) (s 3) (s 0) :=
    ⟨(hc 0).1,(hc 0).2,abs_nonneg _,abs_nonneg _,prev,(seam 0 (by decide)).1⟩
  have F1 : AtCuff (h 1) (s 0) (s 1) :=
    ⟨(hc 1).1,(hc 1).2,abs_nonneg _,abs_nonneg _,(seam 0 (by decide)).2,(seam 1 (by decide)).1⟩
  have F2 : AtCuff (h 2) (s 1) (s 2) :=
    ⟨(hc 2).1,(hc 2).2,abs_nonneg _,abs_nonneg _,(seam 1 (by decide)).2,(seam 2 (by decide)).1⟩
  have F3 : AtCuff (h 3) (s 2) (s 3) :=
    ⟨(hc 3).1,(hc 3).2,abs_nonneg _,abs_nonneg _,(seam 2 (by decide)).2,(seam 3 (by decide)).1⟩
  have T := W.close hp
  simp only [product,if_neg (not_lt.mpr hi),next 0 (by decide),next 1 (by decide),
    next 2 (by decide),next 3 (by decide)] at T
  constructor
  · apply budget F0 F2 (w 0) (w 1) (w 2) (w 3) pos short
    simpa only [w,triple,assoc] using T
  · apply budget F1 F3 (w 1) (w 2) (w 3) (w 0) pos short
    simp only [triple,assoc,w]
    simp only [assoc] at T
    rw [cycle (Development.boost (s 3))] at T
    simp only [assoc] at T
    rw [cycle (diagonal (halfTurn x i 0 r))] at T
    simpa only [assoc] using T

#print axioms opposite
end
end Klein.CuffCost
