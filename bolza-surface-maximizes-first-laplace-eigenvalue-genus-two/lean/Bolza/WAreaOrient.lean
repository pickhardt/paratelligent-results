import WAreaChange
import WAreaPosition

/-! # Orienting the six polynomial disks

A disk representative acts by a real isometry in centered charts.
Conjugating the disk parameter when necessary makes this action a
rotation. Its phase combines with the ordinary recentering phase to
give the transition into each centered surface chart. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Mirrors QCenter Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

private theorem orthogonal (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ((∀ w, A w = u*w) ∨ (∀ w, A w = u*star w)) := by
  have hu : ‖A 1‖ = 1 := by rw [A.norm_map,norm_one]
  let R := rotate (A 1) hu
  let B := A.trans R.symm
  have e : B 1 = 1 := by
    change R.symm (A 1) = 1
    rw [← show R 1 = A 1 from mul_one _,R.symm_apply_apply]
  have h : (B Complex.I).re = 0 := by
    have k := B.inner_map_map (1:ℂ) Complex.I
    rw [e] at k
    simpa [Complex.inner] using k
  have t : (B Complex.I).im ^ 2 = 1 := by
    have k : ‖B Complex.I‖^2 = 1 := by rw [B.norm_map,Complex.norm_I,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply,h,zero_mul,zero_add] at k
    exact (pow_two _).trans k
  have b (w : ℂ) : B w = (w.re:ℂ) + (w.im:ℂ) * B Complex.I := by
    have k : w.re • (1:ℂ) + w.im • Complex.I = w := by
      simp [Complex.real_smul,Complex.re_add_im]
    have j := (congrArg B k).symm
    rw [map_add,map_smul,map_smul,e,Complex.real_smul,Complex.real_smul,mul_one] at j
    exact j
  have a (w : ℂ) : A w = A 1 * B w := (R.apply_symm_apply (A w)).symm
  refine ⟨A 1,hu,?_⟩
  rcases sq_eq_one_iff.mp t with pos|neg
  · left
    have i : B Complex.I = Complex.I := Complex.ext h pos
    intro w
    rw [a w,b,i,Complex.re_add_im]
  · right
    have i : B Complex.I = -Complex.I := by apply Complex.ext <;> simp [h,neg]
    intro w
    rw [a w,b,i]
    congr 1
    apply Complex.ext <;> simp [Complex.star_def]

def orientDisk (e : Bool) (w : ℂ) := if e then star w else w

theorem orient_twice (e : Bool) (w : ℂ) : orientDisk e (orientDisk e w) = w := by
  cases e <;> simp [orientDisk]

theorem orientDisk_norm (e : Bool) (w : ℂ) : ‖orientDisk e w‖ = ‖w‖ := by
  cases e <;> simp [orientDisk]

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}

omit [MeasurableSpace X] in
private theorem rotated_position (D : ℂ → X) (c : Centered p)
    (y : X) (u : ℂ) (hu : ‖u‖ = 1)
    (eq : ∀ z ∈ ball (0:ℂ) 1, D z = p y (u*z)) :
    ∃ r : ℂ → ℂ, Positioned p D r := by
  have aux (b : ℂ) (hb : b ∈ ball (0:ℂ) 1) : u*b ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right,norm_mul,hu,one_mul] using hb
  have local_move (b : ℂ) : ∃ r : ℂ, b ∈ ball (0:ℂ) 1 → ‖r‖ = 1 ∧
      ∀ w ∈ ball (0:ℂ) 1, p (D b) (shift b r w) = D w := by
    by_cases hb : b ∈ ball (0:ℂ) 1
    · obtain ⟨s,hs,move⟩ := c.move y (u*b) (aux b hb)
      refine ⟨s*u, fun _ => ⟨by rw [norm_mul,hs,hu,one_mul],?_⟩⟩
      intro w hw
      have unit : star u * u = 1 := by
        rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hu]
        norm_num
      rw [eq _ hb,eq _ hw,← move _ (aux w hw),shift,star_mul',mul_mul_mul_comm (star u),unit,
        one_mul,← mul_sub,mul_div_assoc,mul_assoc]
    · exact ⟨1,fun h => (hb h).elim⟩
  choose r hr using local_move
  exact ⟨r,hr⟩

structure OrientedDisks (p : X → ℂ → X) (o : X) (f : Frame (Surface.area ν)) where
  reverse : Fin 6 → Bool
  phase : Fin 6 → ℂ → ℂ
  law : ∀ i, Positioned p (fun b => diskPoint p o f i (orientDisk (reverse i) b)) (phase i)

theorem OrientedDisks.exists_of_lifts (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (c : Centered p) : Nonempty (OrientedDisks p o f) := by
  have one (i : Fin 6) : ∃ (e : Bool) (r : ℂ → ℂ),
      Positioned p (fun b => diskPoint p o f i (orientDisk e b)) r := by
    obtain ⟨A,act⟩ := Frame.local_word h c (Flag.head i) o
    obtain ⟨u,hu,t|t⟩ := orthogonal A
    · refine ⟨false,rotated_position _ c (f.act (Flag.head i) o) u hu ?_⟩
      intro z hz
      change f.act (Flag.head i) (p o z) = _
      rw [act _ (by simpa [mem_ball] using hz),t]
    · refine ⟨true,rotated_position _ c (f.act (Flag.head i) o) u hu ?_⟩
      intro z hz
      change f.act (Flag.head i) (p o (star z)) = _
      rw [act _ (by simpa [mem_ball] using hz),t,star_star]
  choose e r law using one
  exact ⟨⟨e,r,law⟩⟩

#print axioms OrientedDisks.exists_of_lifts
end
end Bolza.Quasi.Weight
