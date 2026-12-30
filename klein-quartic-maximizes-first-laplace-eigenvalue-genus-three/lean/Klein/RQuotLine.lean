import RQuotBase
import QDInverse

/-! Openness on the projective curve from an immersed arc through each
point. Near a line, projecting a fixed nonzero vector of that line
selects homogeneous coordinates continuously. A ratio with nonzero
derivative then gives a local coordinate. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

open Filter
namespace LocalLine

def select (p : Triple) (x : KleinCurve) : Triple := paint x.val p

theorem through (p : Triple) (np : Cone p) : select p (ofCone p np) = p :=
  projector_fix _ np.1

theorem select_cont (p : Triple) (i : Fin 3) : Continuous (fun x => select p x i) := by
  simp only [select,paint]
  exact continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)).mul continuous_const

theorem select_valid (p : Triple) (x : KleinCurve) (n : select p x ≠ 0) :
    ∃ h : Cone (select p x), ofCone _ h = x := by
  obtain ⟨_,q,h,rfl⟩ := x
  change paint (projector q) p ≠ 0 at n
  change ∃ t : Cone (paint (projector q) p), ofCone _ t = ofCone q h
  rw [projector_range] at n
  rw [projector_range]
  refine ⟨⟨n,by rw [klein_smul,h.2,mul_zero]⟩,(ofCone_eq _ _).mpr ⟨_,?_,rfl⟩⟩
  intro a
  exact n (by rw [a,zero_smul])

theorem solve {X : Type} [TopologicalSpace X] {x : X}
    {g : ℂ → ℂ} {u : X → ℂ} (hg : Jets.Hol g) (hu : ContinuousAt u x)
    (e : u x = g 0) (d : _root_.deriv g 0 ≠ 0) :
    ∃ z : X → ℂ, ContinuousAt z x ∧ z x = 0 ∧ ∀ᶠ t in 𝓝 x, g (z t) = u t := by
  have hd : HasStrictDerivAt g (_root_.deriv g 0) 0 :=
    hg.hasStrictFDerivAt.hasStrictDerivAt
  have hf := hd.hasStrictFDerivAt_equiv d
  let w := hf.toPartialHomeomorph g
  have src : (0 : ℂ) ∈ w.source := hf.mem_toPartialHomeomorph_source
  have tg : u x ∈ w.target := by rw [e]; exact w.map_source src
  refine ⟨w.symm ∘ u,(w.symm.continuousAt tg).comp hu,?_,?_⟩
  · rw [Function.comp_apply,e]
    exact w.left_inv src
  · filter_upwards [hu.preimage_mem_nhds (w.open_target.mem_nhds tg)] with t ht
    exact w.right_inv ht

theorem complete {X : Type} [TopologicalSpace X] {x : X} {f g : X → Triple}
    (hf : ∀ i, ContinuousAt (fun t => f t i) x) (hg : ∀ i, ContinuousAt (fun t => g t i) x)
    (base : f x = g x) (k : Fin 3) (n : kleinGrad (f x) k ≠ 0)
    (a : ∀ᶠ t in 𝓝 x, klein (f t) = klein (g t))
    (b : ∀ᶠ t in 𝓝 x, ∀ i, i ≠ k → f t i = g t i) :
    ∀ᶠ t in 𝓝 x, f t = g t := by
  have c : ContinuousAt (fun t => ArcLift.polar (f t) (g t) k) x := by
    fin_cases k <;> simp [ArcLift.polar] <;> fun_prop
  have d : ArcLift.polar (f x) (g x) k ≠ 0 := by rw [← base,ArcLift.diagonal];exact n
  filter_upwards [a,b,c.eventually_ne d] with t ht he hn
  funext i
  by_cases e : i = k
  · subst i
    have h := ArcLift.difference (f t) (g t)
    rw [ht,sub_self,sum_eq_single k] at h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
    · intro j _ hj
      rw [he j hj,sub_self,mul_zero]
    · simp
  · exact he i e

end LocalLine
end
end Klein.Stability.Tiles.Triangulation
