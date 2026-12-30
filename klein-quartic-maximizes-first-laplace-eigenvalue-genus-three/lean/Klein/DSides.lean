import CMTiles

/-! # The six closed edges of a simplex tile

The gluing generators are defined on these pairs of vertices.
We will later need a uniform lower bound on the cost of reaching any
edge that misses a given point. -/

namespace Klein.Hexagonal
open Real Set
noncomputable section
set_option Elab.async false

def LiesOn (i : Fin 6) (y : Hull) : Prop :=
  ∀ j, j ≠ i → j ≠ i+1 → y.val j = 0

def OnSide (y : Hull) : Prop := ∃ i : Fin 6, LiesOn i y

theorem onEdge_liesOn (i : Fin 6) (t : ℝ) : LiesOn i (onEdge i (i+1) t) := by
  intro j hj hj'
  simp [onEdge, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']

theorem seamPoint_liesOn (j : Fin 3) (t : ℝ) :
    LiesOn (2 * (j.val : Fin 6) + 1) (seamPoint j t) := by
  unfold seamPoint
  rw [show 2 * (j.val : Fin 6) + 2 = 2 * (j.val : Fin 6) + 1 + 1 by ring]
  exact onEdge_liesOn _ _

theorem rim_liesOn (j : Fin 3) (a t : ℝ) :
    LiesOn (2 * (j.val : Fin 6)) (rim j a t) := onEdge_liesOn _ _

theorem seamPoint_onSide (j : Fin 3) (t : ℝ) : OnSide (seamPoint j t) :=
  ⟨_,seamPoint_liesOn j t⟩

theorem rim_onSide (j : Fin 3) (a t : ℝ) : OnSide (rim j a t) :=
  ⟨_,rim_liesOn j a t⟩

theorem offSide_of_pos {x : Hull} (hx : ∀ i, 0 < x.val i) : ¬ OnSide x := by
  rintro ⟨i,h⟩
  have ex : ∀ k : Fin 6, ∃ j : Fin 6, j ≠ k ∧ j ≠ k+1 := by decide
  obtain ⟨j,hj,hj'⟩ := ex i
  exact (hx j).ne' (h j hj hj')

theorem isClosed_liesOn (i : Fin 6) : IsClosed {x : Hull | LiesOn i x} := by
  simp only [LiesOn, setOf_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

theorem isClosed_onSide : IsClosed {x : Hull | OnSide x} := by
  simp only [OnSide, setOf_exists]
  exact isClosed_iUnion_of_finite isClosed_liesOn

/-- A family of sides of a tile is uniformly separated from a point if it
contains no zero-cost representative of the point. -/
theorem clearance_if (v : Corners) (x : Hull) (P : Fin 6 → Prop)
    (h : ∀ i, P i → ∀ y : Hull, LiesOn i y → chordCost v x y ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, P i → ∀ y : Hull, LiesOn i y → R ≤ chordCost v x y := by
  classical
  let S := ⋃ i : {j // P j}, {y : Hull | LiesOn i.val y}
  have comp : IsCompact S :=
    (isClosed_iUnion_of_finite fun i : {j // P j} => isClosed_liesOn i.val).isCompact
  have hcont : Continuous (fun y => chordCost v x y) :=
    (cost_cont v).comp (continuous_const.prodMk continuous_id)
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz,minimal⟩ := comp.exists_isMinOn hs hcont.continuousOn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    refine ⟨chordCost v x z,lt_of_le_of_ne (cost_ge _ _ _) (h i.val i.property z hi).symm,?_⟩
    intro j hj y hy
    exact minimal (mem_iUnion.mpr ⟨⟨j,hj⟩,hy⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro j hj y hy
    exact False.elim (hs ⟨y,mem_iUnion.mpr ⟨⟨j,hj⟩,hy⟩⟩)

#print axioms clearance_if
end
end Klein.Hexagonal
