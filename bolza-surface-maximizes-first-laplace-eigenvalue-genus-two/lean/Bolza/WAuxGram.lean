import WMarking
import EighteenLinked
import ProjAuxEnergy

/-! # The Gram matrices of the auxiliary pair

Untwist the two generator identities on gradients. Their actions are
the same two real isometries of the coefficient plane as for the glued
scalar pair. The scalar pair has unit norm, whereas the gradient pair
has a common energy that is read from the corrected samples. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

private def ofGram {Y E : Type} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : Fin 2 → Lp E 2 μ) (f : Fin 2 → Y → ℂ) (D : ℝ)
    (G : ∀ i j, ⟪v i,v j⟫_ℝ = if i = j then D else 0)
    (R : ∀ i j, ∀ᵐ x ∂μ, ⟪v i x,v j x⟫_ℝ = (f i x * conj (f j x)).re) :
    Correct.Ortho μ D := by
  have h (i j) : Integrable (fun x => (f i x * conj (f j x)).re) μ ∧
      (∫ x, (f i x * conj (f j x)).re ∂μ) = if i = j then D else 0 := by
    refine ⟨(L2.integrable_inner (𝕜 := ℝ) (v i) (v j)).congr (R i j),?_⟩
    rw [← G,L2.inner_def]
    exact integral_congr_ae (EventuallyEq.symm (R i j))
  have d (i) : Integrable (fun x => ‖f i x‖^2) μ ∧ (∫ x, ‖f i x‖^2 ∂μ) = D := by
    simpa only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,if_true] using h i i
  exact ⟨f 0,f 1,(d 0).1,(d 1).1,(h 0 1).1,(d 0).2,(d 1).2,
    (h 0 1).2.trans (if_neg (by decide))⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    (b : MirrorGerm p q.orbit.mirrors)
    (c : Tube.Centered p) (h : Patches q) (l : SixDisks q)

def auxValues : Correct.Ortho (area ν) 1 :=
  ofGram q.auxScalar (fun i x => (q.auxRep i x : ℂ)) 1
    (orthonormal_iff_ite.mp (q.aux_orthonormal c l.laws.e)) (by
      intro i j
      filter_upwards [q.auxScalar_ae i,q.auxScalar_ae j] with x hi hj
      simp [hi,hj,Realization.auxRep,mul_comm])

def auxAction : EAction h.gluedE := by
  have hm (i : Fin 3) : AEStronglyMeasurable (b.phase i) (area ν) :=
    (continuous_star.measurable.comp (b.axis_measurable c h.meas i)).aestronglyMeasurable
  let T (i : Fin 3) := Weight.twist (q.orbit.mirrors.g i) (q.orbit.mirrors.mp i)
    (b.phase i) (hm i) (b.unit i) i
  have act (i : Fin 3) (j : Fin 2) : ∀ᵐ x ∂area ν, T i (h.gluedE j) x =
      State.extra i (fun k => h.gluedE k x) j := by
    have law : ∀ᵐ x ∂area ν, ∀ j, h.gluedE j (q.orbit.mirrors.g i x) = b.phase i x *
        (if i = 1 then State.extra i (fun k => h.gluedE k x) j
          else star (State.extra i (fun k => h.gluedE k x) j)) :=
      q.auxiliary_law b l.laws.e h.pair_meas i
    filter_upwards [Weight.twist_ae (q.orbit.mirrors.g i) (q.orbit.mirrors.mp i)
      (b.phase i) (hm i) (b.unit i) i (h.gluedE j),law] with x hx hy
    have ne := norm_ne_zero_iff.mp ((b.unit i x).trans_ne one_ne_zero)
    rw [show T i (h.gluedE j) x = _ from hx,hy j,
      show star (b.phase i x) = (b.phase i x)⁻¹ from (Complex.inv_eq_conj (b.unit i x)).symm,
      inv_mul_cancel_left₀ ne]
    by_cases z : i = 1 <;> simp only [z,if_true,if_false,star_star]
  refine ⟨T 1,T 2,-1/2,Mirrors.e,?_,?_,?_,by unfold Mirrors.e; positivity,?_⟩
  · exact Lp.ext (act 1 0)
  · apply Lp.ext
    filter_upwards [act 1 1,Lp.coeFn_neg (h.gluedE 1)] with x e f
    exact e.trans f.symm
  · rw [neg_div]
    exact Mirrors.ee
  · apply Lp.ext
    filter_upwards [act 2 0,Lp.coeFn_add ((-1/2:ℝ) • h.gluedE 0) (Mirrors.e • h.gluedE 1),
      Lp.coeFn_smul (-1/2:ℝ) (h.gluedE 0),Lp.coeFn_smul Mirrors.e (h.gluedE 1)] with x e a u v
    rw [a,Pi.add_apply,u,v]
    exact e

def auxGradients {D : ℝ} (he : ‖h.gluedE 0‖^2 = D) :
    Correct.Ortho (area ν) D :=
  ofGram h.gluedE (fun i => grad p (q.auxRep i)) D (by
      intro i j
      rw [(auxAction b c h l).scalar i j,he]) (by
      intro i j
      have rep (k) : (h.gluedE k : X → ℂ) =ᵐ[area ν] fun x => star (grad p (q.auxRep k) x) :=
        q.aux_gradient_ae k (h.pair_meas k)
      filter_upwards [rep i,rep j] with x a d
      simp [a,d,Complex.inner,Complex.mul_re,mul_comm,Complex.star_def])

#print axioms auxGradients
#print axioms auxAction
#print axioms auxValues
end
end Bolza.Quasi.Surface
