import YProjectTest

/-! # Recovering a measurable shear from its scalar pairings
The choice of the axes need not come with a measurability theorem.
At least one of the three diagonal quadrics is nonzero at every point.
A quadrature pair for each such quadric recovers the actual vector,
with the same formula in both orientations of a chamber. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
set_option synthInstance.maxHeartbeats 160000
open Hurwitz DeckFrame Broken
open scoped RealInnerProductSpace ENNReal

namespace ProjectionLaw


private theorem real_pair (e : Bool) (u w : ℂ) :
    ⟪u,bel e w⟫ • bel e w + ⟪u,bel e (Complex.I*w)⟫ • bel e (Complex.I*w) =
      (‖w‖^2:ℝ) • u := by
  cases e <;> apply Complex.ext <;>
    simp [bel,direct_value,real_inner_eq_re_inner (𝕜:=ℂ),RCLike.re_to_complex,
      RCLike.inner_apply,Complex.real_smul,Complex.sq_norm,Complex.normSq_apply] <;>
    ring

private theorem diagonal (i : Fin 3) (z : Triple) :
    productAt z ⟨i.val,by omega⟩ = z i ^ 2 := by
  fin_cases i <;> simp [productAt,Symmetry.Canonical.mono,pow_two]

private theorem weight_pos (z : Triple) (h : z ≠ 0) :
    0 < ∑ i, ‖z i ^ 2‖^2 := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! e
    exact h (funext e)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (pow_ne_zero _ hi))⟩

section
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  {m : Measure S} {d : Trivialization m}

theorem measurable_vectors (b : Disks d) (f : S → ℂ)
    (weak : ∀ {w : S → ℂ}, w ∈ harmonicSpace d → Integrable (fun x => ⟪f x,w x⟫) m) :
    AEStronglyMeasurable f m := by
  let t (i : Fin 3) (x : S) := ‖b.forms.v x i ^ 2‖^2
  have pair (i : Fin 3) :
      AEMeasurable (fun x => t i x • f x) m := by
    let j : Fin 6 := ⟨i.val,by omega⟩
    let v (n : Bool) := asField d b.forms.v (j,n)
    have test (n : Bool) : AEMeasurable (fun x => ⟪f x,v n x⟫ • v n x) m := by
      have k : v n ∈ harmonicSpace d := b.forms.mem (j,n)
      exact (weak k).aemeasurable.smul k.1.measurable.aemeasurable
    refine ((test false).add (test true)).congr ?_
    filter_upwards with x
    simp only [v,asField,tag,j,diagonal,if_true,Bool.false_eq_true,if_false,one_mul,t]
    exact real_pair _ _ _
  have sum : AEMeasurable (fun x => (∑ i, t i x) • f x) m := by
    simp only [Fin.sum_univ_three,add_smul]
    exact ((pair 0).add (pair 1)).add (pair 2)
  have norm : Measurable (fun x => ∑ i, t i x) := by
    exact (continuous_finset_sum _ (fun i _ => ((b.forms.continuous i).pow 2).norm.pow 2)).measurable
  refine (norm.inv.aemeasurable.smul sum).aestronglyMeasurable.congr ?_
  filter_upwards with x
  exact inv_smul_smul₀ (weight_pos (b.forms.v x) (b.vertex x).1).ne' _

#print axioms measurable_vectors
end
end ProjectionLaw
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
