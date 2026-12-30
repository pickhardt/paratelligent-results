import TwentyLocal

/-! # Orientation of the three disk actions

In each recentered chart the generator is multiplication by a unit,
with conjugation for the two reflections. The source and target chart
phases can change this unit, but both coordinate changes preserve
orientation. We retain that information on the whole open disk.
-/
namespace Bolza.Quasi.Mirrors
open Metric
open Triangle (a)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def orientedPart (i : Fin 3) (z : ℂ) : ℂ := if i = 1 then z else star z

def OrientedDisk (i : Fin 3) (T : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ w : ℂ, ‖w‖ < 1 →
    (T w - T z)/(1-star (T z)*T w) = u * orientedPart i ((w-z)/(1-star z*w))

theorem oriented_star : OrientedDisk 0 star := by
  intro z _
  refine ⟨1,norm_one,?_⟩
  intro w _
  change _ = 1 * star _
  rw [one_mul,star_div₀,star_sub,star_sub,star_one,star_mul,mul_comm (star w)]

theorem oriented_spin : OrientedDisk 1 spin := by
  let u : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I)
  have n : ‖u‖ = 1 := by simpa [u,spin] using norm_spin 1
  have i : star u * u = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,n]
    norm_num
  intro z _
  refine ⟨u,n,?_⟩
  intro w _
  change (u*w-u*z)/(1-star (u*z)*(u*w)) = u*((w-z)/(1-star z*w))
  rw [star_mul,mul_assoc (star z),← mul_assoc (star u),i,one_mul,← mul_sub,mul_div_assoc]

private theorem circle_fraction {A u v z : ℂ}
    (du : 1-A*u ≠ 0) (dv : 1-A*v ≠ 0) (dz : 1-A*z ≠ 0)
    (dw : 1-z*u ≠ 0) (df : 1-((A-z)/(1-A*z))*((A-u)/(1-A*u)) ≠ 0) :
    ((A-u)/(1-A*u)-(A-v)/(1-A*v))/(1-((A-z)/(1-A*z))*((A-u)/(1-A*u))) =
      (-(1-A*z)/(1-A*v))*((u-v)/(1-z*u)) := by
  rw [div_eq_iff df]
  field_simp
  ring

theorem oriented_circle : OrientedDisk 2 circle := by
  intro z hz
  have d := circle_den hz
  have dz := circle_den (z:=star z) (by rw [norm_star]; exact hz)
  rw [star_star] at dz
  let u := -(1-(a:ℂ)*z)/(1-(a:ℂ)*star z)
  have n : ‖u‖ = 1 := by
    have e : star (1-(a:ℂ)*star z) = 1-(a:ℂ)*z := by
      rw [star_sub,star_one,star_mul,star_star,show star (a : ℂ) = a from Complex.conj_ofReal _,
        mul_comm]
    unfold u
    rw [norm_div,norm_neg,← e,norm_star,div_self (norm_ne_zero_iff.mpr d)]
  refine ⟨u,n,?_⟩
  intro w hw
  have mem {t : ℂ} (h : ‖t‖ < 1) : t ∈ ball (0:ℂ) 1 := by
    rwa [mem_ball,dist_zero_right]
  have k := Tube.shift_denom (mem (circle_inside hz)) (mem (circle_inside hw))
  have e : star (circle z) = ((a:ℂ)-z)/(1-(a:ℂ)*z) := by
    rw [circle_star hz,circle,star_star]
  rw [e] at k
  change _ = u * star ((w-z)/(1-star z*w))
  rw [e,star_div₀,star_sub,star_sub,star_one,star_mul,star_star,mul_comm (star w) z]
  have j := Tube.shift_denom (mem (star_inside hz)) (mem (star_inside hw))
  rw [star_star] at j
  exact circle_fraction (circle_den hw) d dz j k

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

theorem oriented_transport (centered : Tube.Centered p) {x : X} {g : X → X}
    {i : Fin 3} {T : ℂ → ℂ} (change : OrientedDisk i T)
    (inside : ∀ z, ‖z‖ < 1 → ‖T z‖ < 1)
    (cov : ∀ z, ‖z‖ < 1 → g (p x z) = p x (T z)) (y : X) :
    ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, (∀ w : ℂ, ‖w‖ < 1 → g (p y w) = p (g y) (A w)) ∧
      ∀ v, A v = A 1 * orientedPart i v := by
  obtain ⟨z,hz,rfl⟩ := onto_center centered x y
  have mz : z ∈ ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
  have mt (w : ℂ) (hw : ‖w‖ < 1) : T w ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right] using inside w hw
  obtain ⟨r,hr,src⟩ := centered.move x z mz
  obtain ⟨s,hs,tgt⟩ := centered.move x (T z) (mt z hz)
  obtain ⟨u,hu,hu'⟩ := change z hz
  let O : ℂ ≃ₗᵢ[ℝ] ℂ := if i = 1 then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE
  have eq (v : ℂ) : O v = orientedPart i v := by
    by_cases h : i = 1 <;> simp only [O,orientedPart,h,if_pos,if_neg] <;> rfl
  let A := O.trans (rotate u hu)
  have hA (w : ℂ) (hw : ‖w‖ < 1) :
      (T w - T z)/(1-star (T z)*T w) = A ((w-z)/(1-star z*w)) := by
    rw [hu' w hw,← eq]
    rfl
  refine ⟨((rotate r hr).symm.trans A).trans (rotate s hs),?_,?_⟩
  · intro v hv
    obtain ⟨w,mw,rfl⟩ := (Tube.shift_bij mz hr).surjOn
      (show v ∈ ball (0:ℂ) 1 by simpa only [mem_ball,dist_zero_right] using hv)
    have hw : ‖w‖ < 1 := by simpa only [mem_ball,dist_zero_right] using mw
    change g (p (p x z) (r * _)) = p (g (p x z))
      (s * A ((rotate r hr).symm (rotate r hr ((w-z)/(1-star z*w)))))
    rw [src w mw, cov w hw, cov z hz,LinearIsometryEquiv.symm_apply_apply,← hA w hw,tgt _ (mt w hw)]
  · intro v
    change s * (u * O (r⁻¹*v)) = s * (u * O (r⁻¹*1)) * orientedPart i v
    rw [eq,eq,mul_one]
    by_cases h : i = 1 <;> simp only [orientedPart,h,if_pos,if_neg,if_false,star_mul] <;> ring

#print axioms oriented_transport
#print axioms oriented_circle
end
end Bolza.Quasi.Mirrors
