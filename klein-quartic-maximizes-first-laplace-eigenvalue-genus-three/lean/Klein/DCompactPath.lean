import CPaths

/-! # From arbitrary distance splits to minimizing paths

A finite set of times can be interpolated by splitting the last
remaining segment. Closed conditions on these finite sets have a
simultaneous solution by compactness of the product. The resulting
function is Lipschitz on the whole interval.
-/
namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

namespace FinitePath
abbrev Time := ↥(Icc (0:ℝ) 1)
variable {Y : Type} [MetricSpace Y]

def trials (x y : Y) (s : Finset Time) : Set (Time → Y) :=
  {f | ∀ u ∈ s, dist x (f u) ≤ u.val * dist x y ∧
    dist (f u) y ≤ (1-u.val) * dist x y ∧
    ∀ t ∈ s, t ≤ u → dist (f u) (f t) ≤ (u.val-t.val) * dist x y}

theorem closed_trials (x y : Y) (s : Finset Time) : IsClosed (trials x y s) := by
  simp only [trials,setOf_forall,setOf_and]
  refine isClosed_iInter fun u => isClosed_iInter fun _ => IsClosed.inter
    (isClosed_le (continuous_const.dist (continuous_apply u)) continuous_const)
    (IsClosed.inter (isClosed_le ((continuous_apply u).dist continuous_const) continuous_const) ?_)
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply u).dist (continuous_apply t)) continuous_const

theorem smaller {x y : Y} {s t : Finset Time} (h : s ⊆ t) : trials x y t ⊆ trials x y s := by
  intro f hf u hu
  obtain ⟨a,b,c⟩ := hf u (h hu)
  exact ⟨a,b,fun v hv => c v (h hv)⟩

variable (h : ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ dist x y →
  ∃ z, dist x z ≤ t ∧ dist z y ≤ dist x y - t)
include h

theorem after_last {x y : Y} {s : Finset Time} {f : Time → Y}
    (hf : f ∈ trials x y s) (u : Time) (hu : ∀ t ∈ s, t < u) :
    ∃ z, dist x z ≤ u.val * dist x y ∧ dist z y ≤ (1-u.val) * dist x y ∧
      ∀ t ∈ s, dist z (f t) ≤ (u.val-t.val) * dist x y := by
  have span : u.val * dist x y ≤ dist x y :=
    mul_le_of_le_one_left dist_nonneg u.property.2
  rcases s.eq_empty_or_nonempty with rfl|ne
  · obtain ⟨z,a,b⟩ := h x y _ (mul_nonneg u.property.1 dist_nonneg) span
    exact ⟨z,a,by linarith only [b],fun t ht => (Finset.not_mem_empty t ht).elim⟩
  let m := s.max' ne
  have hm : m ∈ s := s.max'_mem ne
  obtain ⟨a,b,k⟩ := hf m hm
  have inc : m.val ≤ u.val := (hu m hm).le
  have le : (u.val-m.val) * dist x y ≤ dist (f m) y := by
    linarith only [dist_triangle x (f m) y,span,a]
  obtain ⟨z,p,q⟩ := h (f m) y _ (mul_nonneg (sub_nonneg.mpr inc) dist_nonneg) le
  refine ⟨z,?_,?_,?_⟩
  · linarith only [dist_triangle x (f m) z,p,a]
  · linarith only [q,b]
  · intro t ht
    linarith only [dist_triangle z (f m) (f t),dist_comm z (f m),p,k t ht (s.le_max' t ht)]

theorem finite_trials (x y : Y) (s : Finset Time) : (trials x y s).Nonempty := by
  induction s using Finset.induction_on_max with
  | h0 => exact ⟨fun _ => x,fun u hu => (Finset.not_mem_empty u hu).elim⟩
  | step u s hu ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨z,a,b,k⟩ := after_last h hf u hu
    let g : Time → Y := Function.update f u z
    have gu : g u = z := Function.update_self _ _ _
    have old (t : Time) (ht : t ∈ s) : g t = f t :=
      Function.update_of_ne (hu t ht).ne _ _
    refine ⟨g,?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · rw [gu]
      refine ⟨a,b,?_⟩
      intro t ht _
      rcases Finset.mem_insert.mp ht with rfl|ht
      · simp [gu]
      · rw [old t ht]
        exact k t ht
    · rw [old v hv]
      obtain ⟨c,d,e⟩ := hf v hv
      refine ⟨c,d,?_⟩
      intro t ht le
      rcases Finset.mem_insert.mp ht with he|ht
      · rw [he] at le
        exact (not_le.mpr (hu v hv) le).elim
      · rw [old t ht]
        exact e t ht le

theorem interpolate [CompactSpace Y] (x y : Y) :
    ∃ f : Time → Y, (∀ u, dist x (f u) ≤ u.val * dist x y) ∧
      (∀ u, dist (f u) y ≤ (1-u.val) * dist x y) ∧
      ∀ t u, t ≤ u → dist (f u) (f t) ≤ (u.val-t.val) * dist x y := by
  have dir : Directed (· ⊇ ·) (trials x y) := by
    intro s t
    exact ⟨s ∪ t,smaller Finset.subset_union_left,smaller Finset.subset_union_right⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (trials x y) dir (finite_trials h x y) (fun s => (closed_trials x y s).isCompact)
    (closed_trials x y)
  have k := mem_iInter.mp hf
  refine ⟨f,fun u => (k {u} u (by simp)).1,fun u => (k {u} u (by simp)).2.1,?_⟩
  exact fun t u le => (k {t,u} u (by simp)).2.2 t (by simp) le

omit h in
def clip (t : ℝ) : Time :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

omit h in
theorem clip_mono : Monotone clip :=
  fun _ _ le => max_le_max le_rfl (min_le_min le_rfl le)

omit h in
theorem clip_step {s t : ℝ} (h : s ≤ t) : (clip t).val - (clip s).val ≤ t - s := by
  simp only [clip,max_def,min_def]
  split_ifs <;> linarith

omit h in
theorem clip_cont : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

end FinitePath

open FinitePath

theorem segments_of_split {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (h : ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ dist x y →
      ∃ z, dist x z ≤ t ∧ dist z y ≤ dist x y - t) : Segments Y := by
  intro x y
  obtain ⟨f,a,b,k⟩ := interpolate h x y
  have lipschitz : LipschitzWith ⟨dist x y,dist_nonneg⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (f u) (f v) ≤ dist x y * dist (u.val) (v.val)
    rw [Real.dist_eq,mul_comm]
    rcases le_total v u with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr (show v.val ≤ u.val from le))]
      exact k v u le
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from le)),dist_comm]
      exact k u v le
  refine ⟨f ∘ clip,lipschitz.continuous.comp clip_cont,?_,?_,?_⟩
  · exact (dist_le_zero.mp (by simpa [clip] using a (clip 0) : dist x (f (clip 0)) ≤ 0)).symm
  · exact dist_le_zero.mp (by simpa [clip] using b (clip 1) : dist (f (clip 1)) y ≤ 0)
  · intro s t le
    exact (k _ _ (clip_mono le)).trans (mul_le_mul_of_nonneg_right (clip_step le) dist_nonneg)

#print axioms segments_of_split
end
end Klein.Hexagonal
