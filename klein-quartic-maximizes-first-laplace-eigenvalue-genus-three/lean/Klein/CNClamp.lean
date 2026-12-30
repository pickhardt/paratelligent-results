import CNFrame

/-! # Reflection and extension across a clamped collar boundary -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

open scoped Topology
namespace Fermi

structure Profile (u g : ℝ → ℝ) : Prop where
  cont : Continuous u
  slope : Continuous g
  jet : ∀ x ∈ Icc (0:ℝ) R, HasDerivAt u (g x) x
  van : u R = 0
  left : g 0 = 0
  right : g R = 0

def stop (u : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ R then u x else 0
def reflect (u : ℝ → ℝ) (x : ℝ) := stop u |x|
def signed (g : ℝ → ℝ) (x : ℝ) := if x ≤ 0 then -(stop g (-x)) else stop g x

theorem stop_cont {f : ℝ → ℝ} (h : Continuous f) (v : f R = 0) : Continuous (stop f) :=
  h.if_le continuous_const continuous_id' continuous_const (by intro x e; exact e ▸ v)

theorem glue {f u v : ℝ → ℝ} {x y : ℝ} (l : HasDerivAt u y x) (r : HasDerivAt v y x)
    (a : ∀ t ≤ x, f t = u t) (b : ∀ t ≥ x, f t = v t) : HasDerivAt f y x := by
  have s : HasDerivWithinAt f y (Iic x) x := l.hasDerivWithinAt.congr a (a _ le_rfl)
  have t : HasDerivWithinAt f y (Ici x) x := r.hasDerivWithinAt.congr b (b _ le_rfl)
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using s.union t

namespace Profile
variable {u g : ℝ → ℝ} (h : Profile u g)
include h

theorem stopped {x : ℝ} (p : 0 ≤ x) : HasDerivAt (stop u) (stop g x) x := by
  rcases lt_trichotomy x R with e|e|e
  · rw [show stop g x = g x from if_pos e.le]
    apply (h.jet _ ⟨p,e.le⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds e] with t ht
    exact if_pos ht.le
  · subst x
    rw [show stop g R = g R from if_pos le_rfl]
    refine glue (v:=fun _ => 0) (h.jet _ ⟨p,le_rfl⟩) (by rw [h.right];exact hasDerivAt_const R 0)
      (fun _ ht => if_pos ht) ?_
    intro t ht
    rcases ht.eq_or_lt with rfl|k
    · simp [stop,h.van]
    exact if_neg (not_le.mpr k)
  · rw [show stop g x = 0 from if_neg (not_le.mpr e)]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds e] with t ht
    exact if_neg (not_le.mpr ht)

theorem sign_cont : Continuous (signed g) := by
  have k := stop_cont h.slope h.right
  exact (k.comp continuous_neg).neg.if_le k continuous_id' continuous_const
    (by intro x e; change x = 0 at e; subst x; simp [stop,h.left])

theorem sign_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) R) : signed g x = g x := by
  rcases hx.1.eq_or_lt with e|e
  · rw [← e]; simp [signed,stop,h.left]
  simp [signed,stop,not_le.mpr e,hx.2]

theorem reflected (x : ℝ) : HasDerivAt (reflect u) (signed g x) x := by
  rcases lt_trichotomy x 0 with e|e|e
  · rw [signed,if_pos e.le]
    have k : HasDerivAt (fun t => stop u (-t)) (-stop g (-x)) x := by
      simpa only [mul_neg_one,Function.comp_def] using
        (h.stopped (neg_nonneg.mpr e.le)).comp x (hasDerivAt_id' x).neg
    apply k.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds e] with t ht
    simp [reflect,abs_of_neg ht]
  · subst x
    have k := h.stopped (le_refl (0:ℝ))
    have v : stop g 0 = 0 := by simp [stop,h.left]
    rw [signed,if_pos le_rfl,neg_zero,v,neg_zero]
    rw [v] at k
    have l : HasDerivAt (fun t => stop u (-t)) 0 0 := by
      have j := h.stopped (neg_nonneg.mpr (le_refl (0:ℝ)))
      simpa [v,Function.comp_def] using j.comp 0 (hasDerivAt_id' (0:ℝ)).neg
    exact glue l k (fun t ht => by simp [reflect,abs_of_nonpos ht])
      (fun t ht => by simp [reflect,abs_of_nonneg ht])
  · rw [signed,if_neg (not_le.mpr e)]
    apply (h.stopped e.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds e] with t ht
    simp [reflect,abs_of_pos ht]

end Profile
end Fermi
end
end Klein.Sys
