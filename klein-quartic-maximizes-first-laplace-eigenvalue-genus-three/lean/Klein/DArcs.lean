import DDense
import DSide
import DNet
import DHalf
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # The union of the edges in the glued metric

The image of each edge is nonexpanding for the quotient metric.
Together these images form a compact set of finite Hausdorff length.
Repeated images do not affect the upper bound. -/
namespace Klein.Hexagonal
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1100000

abbrev TileEdge := Fin 4 × Bool × Fin 6

def edgeLength (p : Marking) (j : TileEdge) : ℝ :=
  sideLength (width p (edgeAt j.1 0)) (width p (edgeAt j.1 1))
    (width p (edgeAt j.1 2)) j.2.2

def edgePath (p : Marking) (j : TileEdge) (s : ℝ) : Glued p :=
  place p j.1 j.2.1 (arcPoint j.2.2 (edgeLength p j) s)

def tileBoundary (p : Marking) : Set (Glued p) :=
  ⋃ j : TileEdge, edgePath p j '' Icc 0 (edgeLength p j)

theorem edgeLength_pos (p : Marking) (j : TileEdge) : 0 < edgeLength p j :=
  side_pos (width_pos p _) (width_pos p _) (width_pos p _) j.2.2

theorem edgePath_lipschitz (p : Marking) (j : TileEdge) :
    LipschitzOnWith 1 (edgePath p j) (Icc 0 (edgeLength p j)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rw [← arc_cost (edgeLength_pos p j)
    (edge_pair (width_pos p _) (width_pos p _) (width_pos p _) j.2.2) hs ht]
  exact (net p).realized (.inside j.1 j.2.1 _ _)

theorem isCompact_tileBoundary (p : Marking) : IsCompact (tileBoundary p) :=
  isCompact_iUnion fun j =>
    isCompact_Icc.image_of_continuousOn (edgePath_lipschitz p j).continuousOn

theorem mem_tileBoundary {p : Marking} {v : Fin 4} {b : Bool} {x : Hull}
    (hx : OnSide x) : place p v b x ∈ tileBoundary p := by
  obtain ⟨i,hi⟩ := hx
  let j : TileEdge := (v,b,i)
  obtain ⟨s,hs,rfl⟩ := hi.arc (edgeLength_pos p j)
  exact mem_iUnion.mpr ⟨j,s,hs,rfl⟩

theorem tileInterior_compl_subset (p : Marking) :
    (tileInterior p)ᶜ ⊆ tileBoundary p := by
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨v,b,x⟩ hz
  by_cases hx : OnSide x
  · exact mem_tileBoundary hx
  obtain ⟨y,hy,ey⟩ := positive_of_off (width_pos p (edgeAt v 0))
    (width_pos p (edgeAt v 1)) (width_pos p (edgeAt v 2)) x hx
  exact False.elim (hz ⟨v,b,y,hy,free_eq (direct_zero
    (x:=(v,b,y)) (y:=(v,b,x)) rfl ey)⟩)

section Hausdorff
variable (p : Marking) [MeasurableSpace (Glued p)] [BorelSpace (Glued p)]

theorem tileBoundary_length_le :
    μH[1] (tileBoundary p) ≤ ∑ j : TileEdge, ENNReal.ofReal (edgeLength p j) := by
  unfold tileBoundary
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun j _ => by
    simpa [hausdorffMeasure_real,Real.volume_Icc] using
      (edgePath_lipschitz p j).hausdorffMeasure_image_le (d:=1) zero_le_one

theorem tileBoundary_null {d : ℝ} (hd : 1 < d) : μH[d] (tileBoundary p) = 0 := by
  apply (hausdorffMeasure_zero_or_top hd (tileBoundary p)).resolve_right
  exact ne_of_lt (lt_of_le_of_lt (tileBoundary_length_le p)
    (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top))

theorem ae_tileInterior {d : ℝ} (hd : 1 < d) :
    ∀ᵐ z ∂μH[d], z ∈ tileInterior p :=
  measure_mono_null (tileInterior_compl_subset p) (tileBoundary_null p hd)

end Hausdorff
#print axioms edgePath_lipschitz
#print axioms tileInterior_compl_subset
#print axioms ae_tileInterior
end
end Klein.Hexagonal
