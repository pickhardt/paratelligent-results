import StripArcs

/-! # Joining the pant-side paths at a cuff crossing

Each half has its own real angular lift, based at its perpendicular
foot. The parameters of the same crossing on the two lifted boundary
lines determine the translation needed to join them. We retain an
actual point of the given curve at every level of the joined path. -/
namespace Klein.StripOrder
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000

namespace Arc
private def paste (f g : ℝ → ℝ) (s : ℝ) := if s ≤ 1/2 then f (2*s) else g (2*s-1)

private theorem pasted {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (meet : f 1 = g 0) : ContinuousOn (paste f g) (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 ≤ 1 by norm_num)]
  apply ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc
  · have M : MapsTo (fun x : ℝ => 2*x) (Icc 0 (1/2)) (Icc 0 1) :=
      fun x hx => ⟨by dsimp only; linarith only [hx.1],by dsimp only; linarith only [hx.2]⟩
    exact (hf.comp (by fun_prop) M).congr (fun _ hx => if_pos hx.2)
  · have M : MapsTo (fun x : ℝ => 2*x-1) (Icc (1/2) 1) (Icc 0 1) :=
      fun x hx => ⟨by dsimp only; linarith only [hx.1],by dsimp only; linarith only [hx.2]⟩
    apply (hg.comp (by fun_prop) M).congr
    intro s hs
    rcases hs.1.eq_or_lt with rfl|h
    · norm_num [paste,meet]
    · exact if_neg (not_le.mpr h)

variable {a b : Arc} {k : ℤ}

/-- Join the two halves after translating the second by its integral
sheet difference. Each path can turn back before reaching the cuff. -/
def join (a b : Arc) (k : ℤ) (meet : a.angle 1 = b.angle 0 + k) : Arc where
  angle := paste a.angle (fun s => b.angle s + k)
  height := paste (fun s => a.height s / 2) (fun s => (b.height s + 1)/2)
  horizontal := pasted a.horizontal (b.horizontal.add continuousOn_const) meet
  vertical := pasted (a.vertical.div_const _) ((b.vertical.add continuousOn_const).div_const _)
    (by simp only [a.top,b.bottom,zero_add])
  bounds s hs := by
    unfold paste
    split
    · rename_i h
      have v := a.bounds (2*s) ⟨by linarith only [hs.1],by linarith only [h]⟩
      exact ⟨by linarith only [v.1], by linarith only [v.2]⟩
    · rename_i h
      have v := b.bounds (2*s-1) ⟨by linarith only [h],by linarith only [hs.2]⟩
      exact ⟨by linarith only [v.1], by linarith only [v.2]⟩
  bottom := by norm_num [paste,a.bottom]
  top := by norm_num [paste,b.top]

theorem join_start (meet : a.angle 1 = b.angle 0 + k) :
    (join a b k meet).angle 0 = a.angle 0 := by norm_num [join,paste]

theorem join_end (meet : a.angle 1 = b.angle 0 + k) :
    (join a b k meet).angle 1 = b.angle 1 + k := by norm_num [join,paste]

variable {X : Type*} {chart : ℝ → ℝ → X} {f g : ℝ → X}

/-- Only inclusion in the original curve is needed. No parametrization
of one arc by another, or injectivity of the chart, is required. -/
def Along (a : Arc) (chart : ℝ → ℝ → X) (f : ℝ → X) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∃ t, f t = chart (a.height s) (Int.fract (a.angle s))

theorem join_along (meet : a.angle 1 = b.angle 0 + k)
    (left : a.Along (fun h => chart (h/2)) f)
    (right : b.Along (fun h => chart ((h+1)/2)) f) :
    (a.join b k meet).Along chart f := by
  intro s hs
  by_cases h : s ≤ 1/2
  · simp only [join,paste,if_pos h]
    exact left (2*s) ⟨by linarith only [hs.1],by linarith only [h]⟩
  · simp only [join,paste,if_neg h,Int.fract_add_intCast]
    exact right (2*s-1) ⟨by linarith only [h],by linarith only [hs.2]⟩

theorem Along.apart (ha : a.Along chart f) (hb : b.Along chart g)
    (disjoint : ∀ s t, f s ≠ g t) : a.Apart b := by
  intro s hs t ht height phase
  obtain ⟨u,hu⟩ := ha s hs
  obtain ⟨v,hv⟩ := hb t ht
  rw [height,phase] at hu
  exact disjoint u v (hu.trans hv.symm)

end Arc

/-- A pair of pant-side arcs in one angular chart. The choice of
orientation of the traversed curve can exchange the two arclength
parameters. The reversal also negates the angular coordinate. -/
structure Halves {X : Type*} (chart : ℝ → ℝ → X) (f : ℝ → X) (δ : ℝ)
    (u hand : ℤ) (before after period : ℝ) where
  left : Arc
  right : Arc
  source : left.angle 0 = (u:ℝ)/2
  target : right.angle 1 = δ + (u:ℝ)/2
  origin : ℝ
  forward : Bool
  enter : left.angle 1 = origin + (hand:ℝ) * (if forward then before else -after) / period
  leave : right.angle 0 = origin + (hand:ℝ) * (if forward then after else -before) / period
  first : left.Along (fun h => chart (h/2)) f
  second : right.Along (fun h => chart ((h+1)/2)) f

namespace Halves
variable {X : Type*} {chart : ℝ → ℝ → X} {f g : ℝ → X} {δ : ℝ} {u v hand hand' : ℤ}
  {before after before' after' period : ℝ} {m n : ℤ}
  (A : Halves chart f δ u hand before after period)

theorem meet (hm : (m:ℝ) = (hand:ℝ) * (before-after) / period) :
    A.left.angle 1 = A.right.angle 0 + m := by
  rw [A.enter,A.leave,hm]
  cases A.forward <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring

def arc (hm : (m:ℝ) = (hand:ℝ) * (before-after) / period) : Arc :=
  A.left.join A.right m (A.meet hm)

theorem along (hm : (m:ℝ) = (hand:ℝ) * (before-after) / period) :
    (A.arc hm).Along chart f := Arc.join_along _ A.first A.second

theorem start (hm : (m:ℝ) = (hand:ℝ) * (before-after) / period) :
    (A.arc hm).angle 0 = (u:ℝ)/2 := (Arc.join_start _).trans A.source

theorem finish (hm : (m:ℝ) = (hand:ℝ) * (before-after) / period) :
    (A.arc hm).angle 1 = δ + (u:ℝ)/2 + m := by rw [arc,Arc.join_end,A.target]

include A in
theorem common (B : Halves chart g δ v hand' before' after' period)
    (disjoint : ∀ s t, f s ≠ g t) (pair : u + v = 1)
    (hm : (m:ℝ) = (hand:ℝ) * (before-after) / period)
    (hn : (n:ℝ) = (hand':ℝ) * (before'-after') / period) :
    m = n :=
  Arc.normalized ((A.along hm).apart (B.along hn) disjoint) pair
    (A.start hm) (B.start hn) (A.finish hm) (B.finish hn)

#print axioms along
#print axioms common
end Halves
end
end Klein.StripOrder
