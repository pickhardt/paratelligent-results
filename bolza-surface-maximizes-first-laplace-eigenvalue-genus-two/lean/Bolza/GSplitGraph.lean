import GWeak
import GSplitLpBase
import NineteenCalculus
import NineteenJetPower

/-! # The closed graph of the chart gradient

The smooth domain consists of scalar and gradient representatives in
the same two L² spaces as the weak equation. Both components of the
pullback preserve this domain by the chain rule. Passing to the closure
therefore gives the symmetry on the entire form domain.
-/
namespace Bolza.Green
open MeasureTheory Quasi.Surface Quasi.Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (p : X → ℂ → X)

omit [MeasurableSpace X] in
private theorem constant_grad (r : ℝ) (x : X) :
    grad p (fun _ => r) x = 0 :=
  congrArg Jet.g (AtJet.constant r).2

def smoothPairs : Submodule ℝ (Lp ℝ 2 μ × Lp ℂ 2 μ) where
  carrier := {v | ∃ f, C2 p f ∧ (v.1 : X → ℝ) =ᵐ[μ] f ∧ (v.2 : X → ℂ) =ᵐ[μ] grad p f}
  zero_mem' := by
    refine ⟨fun _ => 0,fun _ => contDiffAt_const,?_,?_⟩
    · exact Lp.coeFn_zero _ _ _
    · filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x h
      exact h.trans (constant_grad p _ x).symm
  add_mem' := by
    rintro u v ⟨f,hf,fu,gu⟩ ⟨g,hg,fv,gv⟩
    refine ⟨fun x => f x + g x,fun x => (hf x).add (hg x),?_,?_⟩
    · filter_upwards [Lp.coeFn_add u.1 v.1,fu,fv] with x a b c
      exact a.trans (congrArg₂ (· + ·) b c)
    · filter_upwards [Lp.coeFn_add u.2 v.2,gu,gv] with x a b c
      exact (a.trans (congrArg₂ (· + ·) b c)).trans
        (congrArg Jet.g (chartJet_add (hf x) (hg x))).symm
  smul_mem' := by
    rintro r v ⟨f,hf,fv,gv⟩
    refine ⟨fun x => r*f x,fun x => contDiffAt_const.mul (hf x),?_,?_⟩
    · filter_upwards [Lp.coeFn_smul r v.1,fv] with x a b
      exact a.trans (congrArg (r * ·) b)
    · filter_upwards [Lp.coeFn_smul r v.2,gv] with x a b
      refine (a.trans (congrArg (r • ·) b)).trans ?_
      have e := congrArg Jet.g (chartRules.mul (AtJet.constant r) (AtJet.ofSmooth (hf x))).2
      simpa only [Jet.mul,smul_zero,add_zero,zero_add,grad,chart] using e.symm

def gradientGraph : WeakGraph (Lp ℝ 2 μ) (Lp ℂ 2 μ) where
  space := (smoothPairs μ p).topologicalClosure
  closed := (smoothPairs μ p).isClosed_topologicalClosure

theorem gradientGraph_const [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [IsFiniteMeasure μ] :
    (ContinuousMap.toLp 2 μ ℝ (1:C(X,ℝ)),0) ∈ (gradientGraph μ p).space := by
  apply (smoothPairs μ p).le_topologicalClosure
  refine ⟨fun _ => 1,fun _ => contDiffAt_const,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (1:C(X,ℝ)),?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x h
  exact h.trans (constant_grad p _ x).symm

variable (J : X ≃ᵐ X) (mp : MeasurePreserving J μ μ)
    (U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (V : Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 μ)
    (A : X → ℂ → ℂ) (hu : ∀ u, ∀ᵐ x ∂μ, U u x = u (J x))
    (hv : ∀ b, ∀ᵐ x ∂μ, V b x = A x (b (J x)))
    (smooth : ∀ f, C2 p f → C2 p (f ∘ J))
    (chain : ∀ f, C2 p f → ∀ x, A x (grad p f (J x)) = grad p (f ∘ J) x)

include mp hu hv smooth chain in
theorem gradientGraph_map {v : Lp ℝ 2 μ × Lp ℂ 2 μ} (m : v ∈ (gradientGraph μ p).space) :
    (U v.1,V v.2) ∈ (gradientGraph μ p).space := by
  refine map_mem_closure (f:=fun w : Lp ℝ 2 μ × Lp ℂ 2 μ => (U w.1,V w.2))
    (s:=(smoothPairs μ p : Set _)) (t:=(smoothPairs μ p : Set _))
    ((U.continuous.comp continuous_fst).prodMk (V.continuous.comp continuous_snd)) m ?_
  rintro w ⟨f,hf,fw,gw⟩
  refine ⟨f ∘ J,smooth f hf,?_,?_⟩
  · filter_upwards [hu w.1,mp.quasiMeasurePreserving.ae fw] with x h e
    exact h.trans e
  · filter_upwards [hv w.2,mp.quasiMeasurePreserving.ae gw] with x h e
    exact (h.trans (congrArg (A x) e)).trans (chain f hf x)

include mp hu hv smooth chain in
theorem gradientGraph_inv (symm : ∀ f, C2 p f → C2 p (f ∘ J.symm))
    (inj : ∀ x, Function.Injective (A x)) (v : Lp ℝ 2 μ × Lp ℂ 2 μ) :
    (U v.1,V v.2) ∈ (gradientGraph μ p).space ↔ v ∈ (gradientGraph μ p).space := by
  refine ⟨?_,gradientGraph_map μ p J mp U V A hu hv smooth chain⟩
  intro h
  have aux : (U.symm (U v.1),V.symm (V v.2)) ∈ (gradientGraph μ p).space := by
    refine map_mem_closure (f:=fun w : Lp ℝ 2 μ × Lp ℂ 2 μ => (U.symm w.1,V.symm w.2))
      (s:=(smoothPairs μ p : Set _)) (t:=(smoothPairs μ p : Set _)) (x:=(U v.1,V v.2))
      ((U.symm.continuous.comp continuous_fst).prodMk
        (V.symm.continuous.comp continuous_snd)) h ?_
    rintro w ⟨f,hf,fw,gw⟩
    refine ⟨f ∘ J.symm,symm f hf,?_,?_⟩
    · have a := hu (U.symm w.1)
      rw [U.apply_symm_apply] at a
      filter_upwards [(mp.symm J).quasiMeasurePreserving.ae a,
        (mp.symm J).quasiMeasurePreserving.ae fw] with x u e
      rw [J.apply_symm_apply] at u
      exact u.symm.trans e
    · have a := hv (V.symm w.2)
      rw [V.apply_symm_apply] at a
      filter_upwards [(mp.symm J).quasiMeasurePreserving.ae a,
        (mp.symm J).quasiMeasurePreserving.ae gw] with x u e
      have k := chain (f ∘ J.symm) (symm f hf) (J.symm x)
      rw [J.apply_symm_apply,show (f ∘ J.symm) ∘ J = f by ext z; simp] at k
      rw [J.apply_symm_apply] at u
      exact inj _ ((u.symm.trans e).trans k.symm)
  simpa only [U.symm_apply_apply,V.symm_apply_apply,Prod.mk.eta] using aux

#print axioms gradientGraph_const
#print axioms gradientGraph_inv
end
end Bolza.Green
