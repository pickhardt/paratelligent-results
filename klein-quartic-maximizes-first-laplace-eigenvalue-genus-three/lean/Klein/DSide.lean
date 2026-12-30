import DRim
import DClear

/-! # No spurious identifications at the boundary of a tile

Every barycentric representative on a given edge admits the arclength
parametrization. Its developed image then determines the representative
uniquely. This need not hold for weights representing interior points. -/
namespace Klein.Hexagonal
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000

variable {i : Fin 6} {x y : Hull}

theorem LiesOn.sum (h : LiesOn i x) : x.val i + x.val (i+1) = 1 := by
  have ne : ∀ j : Fin 6, j ≠ j+1 := by decide
  calc
    _ = ∑ j ∈ ({i,i+1} : Finset (Fin 6)), x.val j := by simp [ne i]
    _ = ∑ j, x.val j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      exact h j hj.1 hj.2
    _ = 1 := x.property.2

theorem LiesOn.ext (hx : LiesOn i x) (hy : LiesOn i y)
    (h : x.val (i+1) = y.val (i+1)) : x = y := by
  apply Subtype.ext
  funext j
  by_cases hi : j = i
  · rw [hi]
    linarith only [hx.sum,hy.sum,h]
  by_cases hj : j = i+1
  · rw [hj,h]
  rw [hx j hi hj,hy j hi hj]

theorem LiesOn.arc (h : LiesOn i x) {a : ℝ} (ha : 0 < a) :
    ∃ s ∈ Icc 0 a, arcPoint i a s = x := by
  let f := fun t : ℝ => sinh t / (sinh (a-t) + sinh t)
  have c : ContinuousOn f (Icc 0 a) :=
    continuous_sinh.continuousOn.div
      ((continuous_sinh.comp (continuous_const.sub continuous_id)).add
        continuous_sinh).continuousOn (fun _ ht => (denominator ha ht).ne')
  have bound : x.val (i+1) ∈ Icc (f 0) (f a) := by
    simp only [f,sinh_zero,zero_div,sub_self,zero_add,div_self (sinh_pos_iff.mpr ha).ne']
    exact ⟨x.property.1 _,by linarith only [h.sum,x.property.1 i]⟩
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc ha.le c bound
  exact ⟨s,hs,LiesOn.ext (onEdge_liesOn i _) h ((arc_weights i ha hs).2.trans e)⟩

theorem LiesOn.rim {j : Fin 3} (h : LiesOn (2 * (j.val : Fin 6)) x)
    {a : ℝ} (ha : 0 < a) : ∃ s ∈ Icc 0 a, rim j a s = x := h.arc ha

theorem LiesOn.seam {j : Fin 3} (h : LiesOn (2 * (j.val : Fin 6) + 1) x) :
    ∃ t ∈ Icc (0:ℝ) 1, seamPoint j t = x := by
  let l := 2 * (j.val : Fin 6) + 1
  have ne : l+1 ≠ l := (show ∀ i : Fin 6, i+1 ≠ i by decide) _
  have ht : x.val (l+1) ∈ Icc (0:ℝ) 1 :=
    ⟨x.property.1 _,by
      have h' : LiesOn l x := h
      linarith only [h'.sum,x.property.1 l]⟩
  refine ⟨_,ht,LiesOn.ext (seamPoint_liesOn _ _) h ?_⟩
  change (onEdge l (2 * (j.val : Fin 6) + 2) (x.val (l+1))).val (l+1) = x.val (l+1)
  rw [show 2 * (j.val : Fin 6) + 2 = l + 1 by unfold l; ring]
  simp [onEdge,min_eq_right ht.2,max_eq_right ht.1,Pi.single_eq_of_ne ne]

theorem side_unique {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x y : Hull} (hx : OnSide x) (h : chordCost (tile a b c) x y = 0) : x = y := by
  obtain ⟨j,hx⟩ := hx
  have hy := (liesOn_transfer ha hb hc j h).mp hx
  have hp := side_pos ha hb hc j
  obtain ⟨s,hs,rfl⟩ := hx.arc hp
  obtain ⟨t,ht,rfl⟩ := hy.arc hp
  rw [arc_cost hp (edge_pair ha hb hc j) hs ht,abs_eq_zero,sub_eq_zero] at h
  rw [h]

#print axioms LiesOn.arc
#print axioms side_unique
end
end Klein.Hexagonal
