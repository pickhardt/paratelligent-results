import CMCompact

/-! # Density of positive representatives

Move a simplex point a positive fraction of the way toward the
barycenter of the six vertices. The quotient map takes this path
continuously to the glued metric. -/
namespace Klein.Hexagonal
open Real Set Topology Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000

def tileInterior (p : Marking) : Set (Glued p) :=
  {z | ∃ (v : Fin 4) (b : Bool) (x : Hull), (∀ i, 0 < x.val i) ∧ place p v b x = z}

theorem dense_positive (p : Marking) :
    Dense {z : Glued p | ∃ (v : Fin 4) (b : Bool) (x : Hull), (∀ i, 0 < x.val i) ∧ place p v b x = z} := by
  change Dense (tileInterior p)
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨v,b,x⟩
  let u : Hull := ⟨fun _ => 1/6, fun _ => by norm_num, by norm_num⟩
  let f := fun t : ℝ => max 0 (min 1 t)
  have flo (t : ℝ) : 0 ≤ f t := le_max_left _ _
  have fhi (t : ℝ) : f t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  let g := fun t : ℝ => (1-f t) • x.val + f t • u.val
  have hg (t : ℝ) : g t ∈ stdSimplex ℝ (Fin 6) :=
    convex_stdSimplex ℝ _ x.property u.property (sub_nonneg.mpr (fhi t)) (flo t)
      (sub_add_cancel _ _)
  let F := fun t : ℝ => place p v b ⟨g t,hg t⟩
  have cf : Continuous f := continuous_const.max (continuous_const.min continuous_id)
  have cg : Continuous g :=
    ((continuous_const.sub cf).smul continuous_const).add (cf.smul continuous_const)
  have cF : Continuous F := (place_cont p v b).comp (cg.subtype_mk hg)
  have e : F 0 = place p v b x := by
    have e₀ : (⟨g 0,hg 0⟩ : Hull) = x := by apply Subtype.ext; simp [g,f]
    exact congrArg (place p v b) e₀
  have hF := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (cF.tendsto 0)
  rw [e] at hF
  apply mem_closure_of_tendsto hF
  refine eventually_mem_nhdsWithin.mono ?_
  intro t ht
  have ft : 0 < f t := lt_max_of_lt_right (lt_min zero_lt_one ht)
  refine ⟨v,b,⟨g t,hg t⟩,?_,rfl⟩
  intro i
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (fhi t)) (x.property.1 i))
    (mul_pos ft (show 0 < u.val i by norm_num [u]))

#print axioms dense_positive
end
end Klein.Hexagonal
