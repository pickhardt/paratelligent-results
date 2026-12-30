import StripOrder
import FTMiranda

/-! # Disjoint arcs with arbitrary height profiles

A strand may double back in the strip. We compare two independent
parameters by the cubical Poincaré–Miranda theorem. Collapsing two
opposite sides of a square to (0,0) and (1,1) makes the angular signs
on those sides depend only on the prescribed endpoints. The other
two sides compare a boundary height with an arbitrary height. -/
namespace Klein.StripOrder
open Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

structure Arc where
  angle : ℝ → ℝ
  height : ℝ → ℝ
  horizontal : ContinuousOn angle (Icc 0 1)
  vertical : ContinuousOn height (Icc 0 1)
  bounds : ∀ s ∈ Icc (0:ℝ) 1, height s ∈ Icc (0:ℝ) 1
  bottom : height 0 = 0
  top : height 1 = 1

namespace Arc
variable {a b : Arc}

/-- Disjoint images after reduction of the angular coordinate modulo one. -/
def Apart (a b : Arc) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, a.height s = b.height t →
    Int.fract (a.angle s) ≠ Int.fract (b.angle t)

theorem Apart.symm (h : a.Apart b) : b.Apart a :=
  fun s hs t ht e => (h t ht s hs e.symm).symm

private abbrev Square := Bool → ℝ
private def proj (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem inRange (x : ℝ) : proj x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem proj_zero {x : ℝ} (h : x ≤ 0) : proj x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private theorem proj_one {x : ℝ} (h : 1 ≤ x) : proj x = 1 := by
  rw [proj,min_eq_left h,max_eq_right zero_le_one]

private def left (x : Square) := proj (x false + (1-x true)/2)
private def right (x : Square) := proj (x false + (1+x true)/2)

private theorem left_range (x : Square) : left x ∈ Icc (0:ℝ) 1 := inRange _
private theorem right_range (x : Square) : right x ∈ Icc (0:ℝ) 1 := inRange _

private theorem ends (x : Square) (hx : x ∈ closedBall (0:Square) 1) :
    (x false = -1 → left x = 0 ∧ right x = 0) ∧
    (x false = 1 → left x = 1 ∧ right x = 1) := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hx
  have bound := hx true
  rw [Real.norm_eq_abs,abs_le] at bound
  constructor
  · intro e
    constructor <;> apply proj_zero <;> linarith
  · intro e
    constructor <;> apply proj_one <;> linarith

private theorem edges (a b : Arc) (x : Square) :
    (x true = -1 → b.height (right x) ≤ a.height (left x)) ∧
    (x true = 1 → a.height (left x) ≤ b.height (right x)) := by
  constructor
  · intro e
    rcases le_total (x false) 0 with h|h
    · rw [right,proj_zero (by linarith),b.bottom]
      exact (a.bounds _ (left_range x)).1
    · rw [left,proj_one (by linarith),a.top]
      exact (b.bounds _ (right_range x)).2
  · intro e
    rcases le_total (x false) 0 with h|h
    · rw [left,proj_zero (by linarith),a.bottom]
      exact (b.bounds _ (right_range x)).1
    · rw [right,proj_one (by linarith),b.top]
      exact (a.bounds _ (left_range x)).2

private theorem compose (f : ℝ → ℝ) (h : ContinuousOn f (Icc 0 1)) :
    Continuous (fun x => f (left x)) ∧ Continuous (fun x => f (right x)) := by
  have L : Continuous left := by unfold left proj; fun_prop
  have R : Continuous right := by unfold right proj; fun_prop
  exact ⟨h.comp_continuous L left_range,h.comp_continuous R right_range⟩

/-- If one lift starts below an integral translate, it ends below the
same translate. The extra term in the height equation makes the lower
wall strict and disappears at every zero of the angular equation. -/
theorem Apart.below (apart : a.Apart b) (k : ℤ)
    (first : b.angle 0 - a.angle 0 < k) : b.angle 1 - a.angle 1 < k := by
  by_contra! last
  let A : Square → ℝ := fun x => b.angle (right x) - a.angle (left x) - k
  let D : Square → ℝ := fun x => b.height (right x) - a.height (left x)
  have ca : Continuous A := ((compose _ b.horizontal).2.sub
    (compose _ a.horizontal).1).sub continuous_const
  have cd : Continuous D := (compose _ b.vertical).2.sub (compose _ a.vertical).1
  have miss (x : Square) (ax : A x = 0) (dx : D x = 0) : False := by
    apply apart _ (left_range x) _ (right_range x) (sub_eq_zero.mp dx).symm
    exact (Int.fract_eq_fract.mpr ⟨k,sub_eq_zero.mp ax⟩).symm
  let F : Square → Square := fun x i => if i then D x + x true * |A x| else A x
  have cf : Continuous F := by
    apply continuous_pi
    intro i
    cases i
    · exact ca
    · exact cd.add ((continuous_apply true).mul ca.abs)
  obtain ⟨x,_,h⟩ := Cubical.miranda zero_lt_one F cf.continuousOn (by
    intro x hx i
    cases i
    · change (x false = -1 → A x < 0) ∧ (x false = 1 → 0 ≤ A x)
      constructor
      · intro e
        obtain ⟨l,r⟩ := (ends x hx).1 e
        rw [show A x = b.angle 0 - a.angle 0 - k by simp only [A,l,r]]
        exact sub_neg.mpr first
      · intro e
        obtain ⟨l,r⟩ := (ends x hx).2 e
        rw [show A x = b.angle 1 - a.angle 1 - k by simp only [A,l,r]]
        exact sub_nonneg.mpr last
    · change (x true = -1 → D x + x true * |A x| < 0) ∧
        (x true = 1 → 0 ≤ D x + x true * |A x|)
      constructor
      · intro e
        have nd : D x ≤ 0 := sub_nonpos.mpr ((edges a b x).1 e)
        rw [e,neg_one_mul,← sub_eq_add_neg]
        apply sub_neg.mpr
        rcases nd.eq_or_lt with d|d
        · rw [d]
          exact abs_pos.mpr (fun h => miss x h d)
        · exact d.trans_le (abs_nonneg _)
      · intro e
        rw [e,one_mul]
        exact add_nonneg (sub_nonneg.mpr ((edges a b x).2 e)) (abs_nonneg _))
  have ax : A x = 0 := congrFun h false
  have dx : D x + x true * |A x| = 0 := congrFun h true
  exact miss x ax (by simpa [ax] using dx)

/-- The order of the endpoints in the strip is preserved. -/
theorem Apart.gap (apart : a.Apart b) (start : b.angle 0 - a.angle 0 ∈ Ioo (0:ℝ) 1) :
    b.angle 1 - a.angle 1 ∈ Ioo (0:ℝ) 1 := by
  have hi := apart.below 1 (by simpa using start.2)
  have lo := apart.symm.below 0 (by rw [Int.cast_zero]; linarith only [start.1])
  rw [Int.cast_zero] at lo
  exact ⟨by linarith only [lo], by simpa using hi⟩

variable {δ r : ℝ} {m n : ℤ}

theorem ordered (apart : a.Apart b) (start : b.angle 0 - a.angle 0 ∈ Ioo (0:ℝ) 1)
    (offset : r ∈ Ioo (0:ℝ) 1) (a1 : a.angle 1 = δ + m) (b1 : b.angle 1 = δ + r + n) :
    m = n :=
  equal_of_gap (apart.gap start) offset (by rw [a1,b1]; ring)

theorem common (apart : a.Apart b) (a0 : a.angle 0 = 0) (b0 : b.angle 0 = 1/2)
    (a1 : a.angle 1 = δ + m) (b1 : b.angle 1 = δ + 1/2 + n) : m = n :=
  ordered apart (by norm_num [a0,b0]) (by norm_num) a1 b1


/-- Opposite rim coordinates account for a full turn when the foot bit
is one. Neither strand has to be designated first. -/
theorem paired {u v : ℤ} (apart : a.Apart b) (pair : u + v = 1)
    (a0 : a.angle 0 = (u:ℝ)/2) (b0 : b.angle 0 = (v:ℝ)/2)
    (a1 : a.angle 1 = δ - (u:ℝ)/2 + m) (b1 : b.angle 1 = δ - (v:ℝ)/2 + n) :
    m - u = n - v := by
  have sum : (u:ℝ) + (v:ℝ) = 1 := by exact_mod_cast pair
  have upper := apart.below v (by linarith only [sum,a0,b0])
  have lower := apart.symm.below u (by linarith only [sum,a0,b0])
  apply equal_of_gap (d := b.angle 1 - a.angle 1 + (u:ℝ)) (r := 1/2)
  · constructor <;> linarith only [sum,upper,lower]
  · norm_num
  · rw [a1,b1,Int.cast_sub,Int.cast_sub]
    linarith only [sum]

/-- After converting the target foot coordinates to the source
orientation, the corrected powers agree exactly. -/
theorem normalized {u v : ℤ} (apart : a.Apart b) (pair : u + v = 1)
    (a0 : a.angle 0 = (u:ℝ)/2) (b0 : b.angle 0 = (v:ℝ)/2)
    (a1 : a.angle 1 = δ + (u:ℝ)/2 + m) (b1 : b.angle 1 = δ + (v:ℝ)/2 + n) :
    m = n := by
  have eq := paired (δ := δ) (m := m + u) (n := n + v) apart pair a0 b0
    (by rw [a1,Int.cast_add]; ring) (by rw [b1,Int.cast_add]; ring)
  simpa using eq

#print axioms normalized
#print axioms paired
#print axioms Apart.below
#print axioms common
end Arc
end
end Klein.StripOrder
