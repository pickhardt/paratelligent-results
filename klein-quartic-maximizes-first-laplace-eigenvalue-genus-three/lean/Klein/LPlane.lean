import LArea
/-! # Small crossing rectangles in the spatial plane -/
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

def coord (r : Bool) (i : ℕ) (x : ℝ) := (sign r:ℝ) * Axis.dist i x
theorem coord_step (r : Bool) (i : ℕ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |coord r i x - coord r i y| ≤ 1/6 := by
  cases r <;> norm_num [coord,Axis.dist,sign] <;> rw [abs_le] <;>
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem coord_inj (r : Bool) (i : ℕ) : Function.Injective (coord r i) := by
  intro x y e
  cases r <;> norm_num [coord,Axis.dist,sign] at e <;> linarith

theorem spatial_estimate (p q : Plane) :
    2*separation p q ≤ 2+(p.1-q.1)^2+(p.2-q.2)^2 := by
  have tm (u : Plane) : (time u)^2 = 1+u.1^2+u.2^2 := Real.sq_sqrt (by positivity)
  unfold separation
  linarith only [sq_nonneg (time p-time q),tm p,tm q]

namespace Face
variable {a b c ell : ℝ} (w : Axis.Crossing a b c) (k : ℕ × ℕ) (r s : Bool)

def map (p : Plane) := spatial w (coord r k.1 p.1) (coord s k.2 p.2)
theorem injective : Function.Injective (map w k r s) := by
  intro p q e
  have e' := congrArg (fun z : Plane => w.u*z.1 + w.v*z.2) e
  dsimp only [map] at e'
  rw [(recover _ _ _).2,(recover _ _ _).2] at e'
  exact Prod.ext (coord_inj r k.1 (congrArg Prod.fst e)) (coord_inj s k.2 e')

def supp (a b c : ℝ) := a ∈ box ∧ b ∈ box ∧ c ∈ box
theorem control (h : supp a b c) : |w.u| ≤ 1 ∧ 1/2 ≤ w.v := by
  have t := window h.2.1 h.2.2 h.1
  rw [← w.angle_eq (by linarith only [h.2.1.1]) (by linarith only [h.2.2.1])] at t
  have v : w.u^2 ≤ 0.85^2 := pow_le_pow_left₀ (by linarith only [t.1]) t.2 2
  exact ⟨abs_le.mpr ⟨by linarith only [t.1],by linarith only [t.2]⟩,
    le_of_sq_le_sq (by linarith only [w.unit,v]) w.orientation.le⟩

theorem small (h : supp a b c) (he : 3.92932 < ell) (p : Plane) (hp : p ∈ Q)
    (q : Plane) (hq : q ∈ Q) : separation (map w k r s p) (map w k r s q) < cosh ell := by
  have f := coord_step r k.1 hp.1 hq.1
  have g := coord_step s k.2 hp.2 hq.2
  obtain ⟨u,v⟩ := control w h
  have z : |(map w k r s p).2 - (map w k r s q).2| ≤ 1 := by
    dsimp only [map,spatial]
    rw [← sub_div,sub_sub_sub_comm,← mul_sub,abs_div,abs_of_pos w.orientation,
      div_le_iff₀ w.orientation]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have l := mul_le_mul u f (abs_nonneg _) (by norm_num)
    linarith only [l,g,v]
  have t : |(map w k r s p).1 - (map w k r s q).1| ≤ 1/6 := f
  have sq {x d : ℝ} (hx : |x| ≤ d) : x^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  linarith only [spatial_estimate (map w k r s p) (map w k r s q),sq z,sq t,large he]

def slope (r : Bool) (A : Plane →L[ℝ] ℝ) := (sign r:ℝ) • ((6:ℝ)⁻¹ • A)
abbrev D₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev D₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
def D : Plane →L[ℝ] Plane := (slope r D₁).prod
  (w.v⁻¹ • (slope s D₂ - w.u • slope r D₁))

theorem derivative (p : Plane) : HasFDerivAt (map w k r s) (D w r s) p := by
  have l : HasFDerivAt (fun p : Plane => coord r k.1 p.1) (slope r D₁) p := by
    simp only [coord,Axis.dist,div_eq_inv_mul,slope]
    exact ((hasFDerivAt_fst.const_add _).const_mul _).const_mul _
  have m : HasFDerivAt (fun p : Plane => coord s k.2 p.2) (slope s D₂) p := by
    simp only [coord,Axis.dist,div_eq_inv_mul,slope]
    exact ((hasFDerivAt_snd.const_add _).const_mul _).const_mul _
  unfold map spatial
  simp only [div_eq_inv_mul]
  exact l.prodMk ((m.sub (l.const_mul _)).const_mul _)

def patch (h : supp a b c) (he : 3.92932 < ell) : Patch ell where
  φ := map w k r s
  smooth p := (derivative w k r s p).differentiableAt
  injective := (injective w k r s).injOn
  small := small w k r s h he

theorem jacobian (h : supp a b c) (he : 3.92932 < ell) (p : Plane) :
    (patch w k r s h he).jacobian p =
      jac w ((sign r:ℝ)*sign s) * density (map w k r s p) := by
  have eq : (D w r s).det =
      (spatial w (1/6) 0).1*(spatial w 0 ((sign r:ℝ)*sign s/6)).2 -
      (spatial w 0 ((sign r:ℝ)*sign s/6)).1*(spatial w (1/6) 0).2 := by
    rw [det_apply]
    simp [D,D₁,D₂,slope,spatial]
    ring
  unfold Patch.jacobian
  dsimp only [patch]
  rw [(derivative w k r s p).fderiv,eq]
  rfl

#print axioms jacobian
end Face

end Patches
end
end Klein.Spline.Deck
