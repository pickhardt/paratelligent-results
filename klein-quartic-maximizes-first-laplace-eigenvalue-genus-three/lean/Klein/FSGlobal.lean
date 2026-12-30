import FSArea

/-! A compact-space localization lemma that does not require
a negligible-boundary assertion about the seams of the triangles. -/
namespace Klein.Hexagonal.Stretch
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

variable {Y X : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

omit [CompactSpace X] in
theorem Within.add {k a b c d : ℝ≥0∞} (h : Within k a b) (v : Within k c d) :
    Within k (a + c) (b + d) := by
  unfold Within
  rw [mul_add,mul_add]
  exact ⟨add_le_add h.1 v.1,add_le_add h.2 v.2⟩

theorem extend_compact (a b : Measure X) {r : ℝ≥0∞} {S : Set X} (fin : a S ≠ ⊤)
    (g : ∀ K ⊆ S, IsCompact K → a K ≤ r * b K) :
    ∀ T ⊆ S, MeasurableSet T → a T ≤ r * b T := by
  intro T hT m
  haveI : IsFiniteMeasure (a.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr fin⟩
  have eq : a T = a.restrict S T := by
    rw [Measure.restrict_apply m,inter_eq_self_of_subset_left hT]
  rw [eq,m.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun c => ?_
  rw [Measure.restrict_apply c.measurableSet,inter_eq_self_of_subset_left (hK.trans hT)]
  exact (g K (hK.trans hT) c).trans (mul_le_mul_left' (measure_mono hK) _)

theorem globalize (a b : Measure X) [IsFiniteMeasure a] {p : Y → X}
    (cp : Continuous p) (op : Function.Surjective p)
    {r : ℝ≥0∞} (fin : r ≠ ⊤)
    (g : ∀ x, ∃ U ∈ 𝓝 x, ∀ K ⊆ U, IsCompact K → Within r (a (p '' K)) (b (p '' K))) :
    ∀ T, MeasurableSet T → Within r (a T) (b T) := by
  let P := fun S : Set Y => ∃ D, S ⊆ D ∧ IsCompact D ∧
    ∀ T ⊆ p '' D, MeasurableSet T → Within r (a T) (b T)
  have h : P univ := by
    apply isCompact_univ.induction_on (p:=P)
    · refine ⟨∅,Subset.rfl,isCompact_empty,?_⟩
      intro T sub _
      rw [image_empty,subset_empty_iff] at sub
      simp [sub,Within]
    · rintro S T i ⟨D,j,d,z⟩
      exact ⟨D,i.trans j,d,z⟩
    · rintro S T ⟨D,i,d,hD⟩ ⟨C,j,c,hC⟩
      refine ⟨D ∪ C,union_subset_union i j,d.union c,?_⟩
      intro A s m
      rw [image_union] at s
      have q := (d.image cp).measurableSet
      rw [← measure_inter_add_diff A q,← measure_inter_add_diff (μ:=b) A q]
      refine (hD _ inter_subset_right (m.inter q)).add (hC _ ?_ (m.diff q))
      exact fun z hz => (s hz.1).resolve_left hz.2
    · intro x _
      obtain ⟨U,u,h⟩ := g x
      obtain ⟨D,n,c,t⟩ := exists_mem_nhds_isClosed_subset u
      have d := c.isCompact
      have v : ∀ K ⊆ p '' D, IsCompact K → Within r (a K) (b K) := by
        intro K s cm
        have l := d.inter_right (cm.isClosed.preimage cp)
        have e : p '' (D ∩ p ⁻¹' K) = K := by
          apply Subset.antisymm
          · exact image_subset_iff.mpr inter_subset_right
          · intro y hy
            obtain ⟨z,hz,rfl⟩ := s hy
            exact ⟨z,⟨hz,hy⟩,rfl⟩
        rw [← e]
        exact h _ (inter_subset_left.trans t) l
      have bf : b (p '' D) ≠ ⊤ := ne_top_of_le_ne_top
        (ENNReal.mul_ne_top fin (measure_ne_top a _)) (h D t d).2
      refine ⟨D,by rwa [nhdsWithin_univ],D,Subset.rfl,d,?_⟩
      intro A s m
      exact ⟨extend_compact a b (measure_ne_top _ _) (fun K l w => (v K l w).1) A s m,
        extend_compact b a bf (fun K l w => (v K l w).2) A s m⟩
  obtain ⟨D,d,_,z⟩ := h
  rw [univ_subset_iff.mp d,image_univ,op.range_eq] at z
  exact fun T => z T (subset_univ T)

theorem limit_le {a b : ℝ≥0∞} (h : ∀ k : ℝ≥0, 1 < (k : ℝ) → a ≤ (k:ℝ≥0∞)^4 * b) :
    a ≤ b := by
  have t : Tendsto (fun k : ℝ≥0 => (k:ℝ≥0∞)^4) (𝓝[>] 1) (𝓝 1) := by
    simpa using ENNReal.Tendsto.pow (n:=4) ((ENNReal.continuous_coe.tendsto (1:ℝ≥0)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 1)))
  have z := ENNReal.Tendsto.mul_const t (b:=b) (Or.inl one_ne_zero)
  rw [one_mul] at z
  apply ge_of_tendsto z
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact h k (by exact_mod_cast (show (1:ℝ≥0) < k from hk))

#print axioms globalize
#print axioms limit_le
end
end Klein.Hexagonal.Stretch
