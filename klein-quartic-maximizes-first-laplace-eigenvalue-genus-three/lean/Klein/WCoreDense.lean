import WCoreSmooth

/-! # Density of individual smooth jets

The smooth jets form a linear subspace already. Thus every element of
the closed graph is approximable simultaneously in all components by
the jets of individual smooth fields. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

private def mix (c d : ℝ) (f g : ℂ → ℝ) (x : ℂ) := c*f x+d*g x

private theorem line_mix (c d : ℝ) {f g : ℂ → ℝ} (h : Differentiable ℝ f)
    (k : Differentiable ℝ g) (z w : ℂ) :
    _root_.deriv (fun t => mix c d f g (along z w t)) 0 =
      c * _root_.deriv (fun t => f (along z w t)) 0 +
      d * _root_.deriv (fun t => g (along z w t)) 0 := by
  have l {u : ℂ → ℝ} (e : Differentiable ℝ u) :
      DifferentiableAt ℝ (fun t => u (along z w t)) 0 :=
    (e (along z w 0)).comp _ (Jet.affine z w).differentiableAt
  exact (((l h).hasDerivAt.const_mul c).add ((l k).hasDerivAt.const_mul d)).deriv

private theorem partial_mix (c d : ℝ) {f g : ℂ → ℝ} (h : Differentiable ℝ f)
    (k : Differentiable ℝ g) (i : Bool) :
    rpartialLine i (mix c d f g) = mix c d (rpartialLine i f) (rpartialLine i g) :=
  funext fun z => line_mix c d h k z (Jet.direction i)

private theorem diff_partial {f : ℂ → ℝ} (h : ContDiff ℝ 2 f) (i : Bool) :
    Differentiable ℝ (rpartialLine i f) := by
  have e : rpartialLine i f = fun z => fderiv ℝ f z (Jet.direction i) :=
    funext fun z => ((h.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (Jet.affine z (Jet.direction i)) (by simp)).deriv
  rw [e]
  have t : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact (t.differentiable le_rfl).clm_apply (differentiable_const _)

private theorem jet_mix (c d : ℝ) {f g : ℂ → ℝ} (h : ContDiff ℝ 2 f)
    (k : ContDiff ℝ 2 g) :
    (∀ z i, rgradient (mix c d f g) z i = c*rgradient f z i+d*rgradient g z i) ∧
    (∀ z i j, rhessianAt (mix c d f g) z i j = c*rhessianAt f z i j+d*rhessianAt g z i j) ∧
    (∀ s b y, rtraceAt (mix c d f g) s b y = c*rtraceAt f s b y+d*rtraceAt g s b y) ∧
    (∀ s y, tangential (mix c d f g) s y = c*tangential f s y+d*tangential g s y) := by
  have l := h.differentiable (by norm_num)
  have m := k.differentiable (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · intro z i
    simp only [rgradient,partial_mix c d l m,mix]
    ring
  · intro z i j
    simp only [rhessianAt,partial_mix c d l m,partial_mix c d (diff_partial h i) (diff_partial k i)]
    unfold mix
    ring
  · intro s b y
    cases b
    · rfl
    · simp only [rtraceAt,if_true,line_mix c d l m]
      ring
  · intro s y
    simp only [tangential,line_mix c d l m]
    ring

private theorem ae_mix {X : Type} [MeasurableSpace X] {m : Measure X}
    {x y : RealL2 m} {f g : X → ℝ} (c d : ℝ)
    (h : ∀ᵐ z ∂m, x z = f z) (k : ∀ᵐ z ∂m, y z = g z) :
    ∀ᵐ z ∂m, (c • x + d • y : RealL2 m) z = c*f z+d*g z := by
  filter_upwards [Lp.coeFn_add (c • x) (d • y),Lp.coeFn_smul c x,
    Lp.coeFn_smul d y,h,k] with z a b e hx hy
  simp only [a,Pi.add_apply,b,e,Pi.smul_apply,hx,hy,smul_eq_mul]

private def jets : Set Raw := {w | ∃ P : RealField, (∀ i, ContDiff ℝ 2 (P i)) ∧ HasJet P w}

private theorem linear_mix (c d : ℝ) {x y : Raw} (h : x ∈ jets) (k : y ∈ jets) :
    c • x + d • y ∈ jets := by
  obtain ⟨P,hP,a⟩ := h
  obtain ⟨Q,hQ,b⟩ := k
  have j (i) := jet_mix c d (hP i) (hQ i)
  refine ⟨fun i => mix c d (P i) (Q i),
    fun i => (contDiff_const.mul (hP i)).add (contDiff_const.mul (hQ i)),
    ae_mix c d a.value b.value,?_,?_,?_,?_,?_⟩
  · intro i
    filter_upwards [ae_mix c d (a.first i) (b.first i)] with z hz
    exact hz.trans ((j z.1).1 _ _).symm
  · intro i l
    filter_upwards [ae_mix c d (a.second i l) (b.second i l)] with z hz
    exact hz.trans ((j z.1).2.1 _ _ _).symm
  · intro i
    filter_upwards [ae_mix c d (a.left i) (b.left i)] with z hz
    exact hz.trans ((j _).2.2.1 _ _ _).symm
  · intro i
    filter_upwards [ae_mix c d (a.right i) (b.right i)] with z hz
    refine hz.trans ?_
    rw [(j _).2.2.1]
    cases i <;> simp [reverse]
    ring
  · intro i
    filter_upwards [ae_mix c d (a.tangent i) (b.tangent i)] with z hz
    exact hz.trans ((j _).2.2.2 _ _).symm

def smoothJets : Submodule ℝ Raw where
  carrier := jets
  zero_mem' := by
    obtain ⟨u,h⟩ := smooth_jet (fun _ _ => 0) (fun _ => contDiff_const)
    have m : u.val ∈ jets := ⟨_,fun _ => contDiff_const,h⟩
    simpa only [zero_smul,add_zero] using linear_mix 0 0 m m
  add_mem' := by
    intro x y h k
    simpa only [one_smul] using linear_mix 1 1 h k
  smul_mem' := by
    intro c x h
    simpa only [zero_smul,add_zero] using linear_mix c 0 h h

theorem mem_smoothJets {x : Raw} : x ∈ smoothJets ↔
    ∃ P : RealField, (∀ i, ContDiff ℝ 2 (P i)) ∧ HasJet P x :=
  Iff.rfl

theorem closure_jets :
    closure {w : Raw | ∃ P : RealField, (∀ i, ContDiff ℝ 2 (P i)) ∧ HasJet P w} =
      (D : Set Raw) := by
  change closure (smoothJets : Set Raw) =
    ((Submodule.span ℝ (smoothJets : Set Raw)).topologicalClosure : Set Raw)
  rw [Submodule.span_eq,Submodule.topologicalClosure_coe]

#print axioms smoothJets
#print axioms closure_jets
end
end Klein.Stability.Tiles.Triangulation.Standard

