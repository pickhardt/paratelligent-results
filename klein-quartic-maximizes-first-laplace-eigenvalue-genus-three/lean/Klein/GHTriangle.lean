import GHFricke
import GHHalf
import GHNormal
import ShortLabels

/-! # Boundary circuits of three crossing curves

The boundary data distinguish a torus, three essential circuits, a
capped hexagon, and one capped triangle. A concurrent crossing belongs
to the last alternative with a degenerate triangle, or to the torus
alternative. For one cap, binary dependence makes the other triangle
separating. The corresponding one-holed torus supplies Fricke data.
-/
namespace Klein.Short
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

/-- h,k are the two straightened triangle lengths, p,q their original
perimeters, and β their mean interior angle. -/
structure Triangles (S P : ℝ) where
  h : ℝ
  k : ℝ
  p : ℝ
  q : ℝ
  β : ℝ
  angle : 0 ≤ β
  hp : 0 ≤ p
  hq : 0 ≤ q
  total : p+q = P
  sysH : S ≤ h
  sysK : S ≤ k
  left : cosh (h/6) ≤ sin (β/2) * cosh (p/6)
  right : cosh (k/6) ≤ sin (β/2) * cosh (q/6)

inductive Neighborhood (lam S P : ℝ) (torus dependent lifts : Prop) : Prop
  | handle (t : torus)
  | essential (a : Triangles S P) (b : ℝ) (sys : S ≤ b)
      (hex : cosh (b/12) ≤ cos (a.β/2) * cosh (P/12))
  | hexDisk (a : Triangles S P) (θ : ℝ) (pos : 0 ≤ θ)
      (regular : sin θ * cosh (P/12) = cos (π/6)) (area : 2*θ ≤ π-a.β)
      (cut : Collar.NormalCut lam (a.h + a.k) 2)
  | triangleDisk (h p β : ℝ) (angle : 0 ≤ β) (disk : 3*β ≤ π)
      (part : 0 ≤ p) (per : p ≤ P) (sys : S ≤ h)
      (ann : cosh (h/6) ≤ sin (β/2) * cosh (p/6))
      (separates : dependent → Nonempty (Fricke S h))
      (chord : lifts)

variable {lam S P : ℝ} {torus dep lifts : Prop}

theorem Triangles.essential (a : Triangles S P) (sys : 3.92932 ≤ S) (b : ℝ)
    (bound : S ≤ b) (hex : cosh (b/12) ≤ cos (a.β/2) * cosh (P/12)) :
    CircuitCase lam P := by
  rcases le_total a.p a.q with h|h
  · exact .allEssential a.h b a.p _ _ a.hp (by linarith only [h,a.total])
      (sin_sq_add_cos_sq _) (sys.trans a.sysH) (sys.trans bound) a.left hex
  · exact .allEssential a.k b a.q _ _ a.hq (by linarith only [h,a.total])
      (sin_sq_add_cos_sq _) (sys.trans a.sysK) (sys.trans bound) a.right hex

theorem Triangles.capped (a : Triangles S P) (sys : 3.92932 ≤ S) (θ : ℝ)
    (pos : 0 ≤ θ) (regular : sin θ * cosh (P/12) = cos (π/6)) (area : 2*θ ≤ π-a.β)
    (cut : Collar.NormalCut lam (a.h + a.k) 2) : CircuitCase lam P := by
  have trial := cut.trial (by decide)
  norm_num only [Nat.cast_ofNat] at trial
  exact .capped (a.h+a.k) (by linarith only [a.sysH,a.sysK,sys]) trial
    (capped_bound a.angle a.total a.hp a.hq a.left a.right pos regular area)

private theorem single_triangle {h p β : ℝ} (sys : 3.92932 ≤ S)
    (angle : 0 ≤ β) (disk : 3*β ≤ π) (part : 0 ≤ p) (per : p ≤ P)
    (ann : cosh (h/6) ≤ sin (β/2) * cosh (p/6))
    (c : Fricke S h) : CircuitCase lam P := by
  have m := Circuit.mono (by norm_num) (show 3.92932/2 ≤ S/2 by linarith only [sys])
  have s : sin (β/2) ≤ 1/2 := by
    rw [← sin_pi_div_six]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith only [angle,disk,pi_pos]
  have k := Circuit.mono (by linarith only [part] : 0 ≤ p/6) (by linarith only [per] : p/6 ≤ P/6)
  refine .separating h ((sub_le_sub_right m _).trans c.bound) ?_
  linarith only [ann,k,mul_le_mul_of_nonneg_right s (cosh_pos (p/6)).le]

theorem Neighborhood.circuit (a : Neighborhood lam S P torus dep lifts)
    (sys : 3.92932 ≤ S) (d : dep) : torus ∨ CircuitCase lam P := by
  cases a with
  | handle t => exact Or.inl t
  | essential b h hs hex => exact Or.inr (b.essential sys h hs hex)
  | hexDisk b θ ht e ar cut => exact Or.inr (b.capped sys θ ht e ar cut)
  | triangleDisk _ _ _ angle disk part per _ ann sep _ =>
    obtain ⟨c⟩ := sep d
    exact Or.inr (single_triangle sys angle disk part per ann c)

theorem Neighborhood.lift (a : Neighborhood lam S P torus dep lifts)
    (sys : 3.92932 ≤ S) (gap : 2.617 ≤ lam) (lo : 0 ≤ P) (hi : P ≤ 3*4.19)
    (free : ¬ torus) : lifts := by
  cases a with
  | handle t => exact (free t).elim
  | essential b h hs hex =>
    exact ((b.essential sys h hs hex).exclude gap lo hi).elim
  | hexDisk b θ ht e ar cut =>
    exact ((b.capped sys θ ht e ar cut).exclude gap lo hi).elim
  | triangleDisk _ _ _ _ _ _ _ _ _ _ chord => exact chord

#print axioms Neighborhood.circuit
#print axioms Neighborhood.lift
end
end Klein.Short
