import GWeakTest
import ProjMeas
import NineteenSurface

/-! # Smooth solutions of the shifted equation

The chart Laplacian defines strong data. Green's formula identifies the
strong pair with the unique weak solution. Spectral completeness then
gives a dense family of sources with smooth solutions.
-/
namespace Bolza.Green
open MeasureTheory Quasi.Surface Quasi.Lens Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} {p : X → ℂ → X}

structure Strong (p : X → ℂ → X) (f : Lp ℝ 2 μ) (u : C(X,ℝ)) : Prop where
  smooth : C2 p u
  shifted : (f : X → ℝ) =ᵐ[μ] fun x => lap p u x + 2*u x

namespace Strong
variable {f g : Lp ℝ 2 μ} {u v : C(X,ℝ)}

omit [CompactSpace X] [BorelSpace X] in
theorem constant (k : ℝ) (h : (f : X → ℝ) =ᵐ[μ] fun _ => k) :
    Strong p f (ContinuousMap.const X (k/2)) := by
  refine ⟨fun _ => contDiffAt_const,?_⟩
  filter_upwards [h] with x e
  have a : lap p (fun _ => k/2) x = 0 := congrArg Jet.l (AtJet.constant _).2
  change f x = lap p (fun _ => k/2) x + 2*(k/2)
  rw [e,a]
  ring

omit [CompactSpace X] [BorelSpace X] in
theorem add (h : Strong p f u) (k : Strong p g v) : Strong p (f+g) (u+v) := by
  refine ⟨fun x => (h.smooth x).add (k.smooth x),?_⟩
  filter_upwards [h.shifted,k.shifted,Lp.coeFn_add f g] with x a b e
  have d : lap p (u+v : C(X,ℝ)) x = lap p u x + lap p v x :=
    congrArg Jet.l (chartJet_add (h.smooth x) (k.smooth x))
  rw [e]
  change f x + g x = _
  rw [a,b,d,ContinuousMap.add_apply]
  ring

omit [CompactSpace X] [BorelSpace X] in
theorem smul (h : Strong p f u) (r : ℝ) : Strong p (r • f) (r • u) := by
  refine ⟨fun x => contDiffAt_const.mul (h.smooth x),?_⟩
  filter_upwards [h.shifted,Lp.coeFn_smul r f] with x a e
  have d : lap p (r • u : C(X,ℝ)) x = r * lap p u x := by
    have t := congrArg Jet.l (chartRules.mul (AtJet.constant r) (AtJet.ofSmooth (h.smooth x))).2
    simpa [Jet.mul,lap,chart] using t
  rw [e]
  change r * f x = _
  rw [a,d,ContinuousMap.smul_apply,smul_eq_mul]
  ring

omit [CompactSpace X] [BorelSpace X] in
theorem sub (h : Strong p f u) (k : Strong p g v) : Strong p (f-g) (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

variable [IsFiniteMeasure μ]
local notation "j" => ContinuousMap.toLp 2 μ ℝ

theorem weak (h : Strong p f u) (a : Calculus μ p)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z) :
    j u = ((gradientGraph μ p).solve (f,0)).1 := by
  have gm := h.smooth.measurable_grad u.continuous.measurable hm
  have mg : MemLp (grad p u) 2 μ :=
    (memLp_two_iff_integrable_sq_norm gm.aestronglyMeasurable).mpr
      (continuous_int (a.intrinsic _ h.smooth).2.1)
  let b := mg.toLp _
  have hb : (b : X → ℂ) =ᵐ[μ] grad p u := mg.coeFn_toLp
  have hu := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ u
  have hd : ((f - (2:ℝ) • j u : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] lap p u := by
    filter_upwards [Lp.coeFn_sub f ((2:ℝ) • j u),Lp.coeFn_smul (2:ℝ) (j u),hu,h.shifted]
      with x e d t r
    rw [e]
    change f x - ((2:ℝ) • j u : Lp ℝ 2 μ) x = _
    rw [d,r]
    change _ - 2 * (j u) x = _
    rw [t,add_sub_cancel_right]
  have test (v) (m : v ∈ smoothPairs μ p) :
      ⟪b,v.2⟫_ℝ = ⟪f - (2:ℝ) • j u,v.1⟫_ℝ := by
    obtain ⟨w,hw,wv,dv⟩ := m
    rw [L2.inner_def,L2.inner_def]
    refine Eq.trans ?_ ((a.green _ h.smooth _ _ hw.cOne).2.2.symm.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hb,dv] with x d e
      rw [d,e,real_inner_comm]
    · apply integral_congr_ae
      filter_upwards [hd,wv] with x d e
      rw [d,e]
      rfl
  have m : (j u,b) ∈ (gradientGraph μ p).space :=
    (smoothPairs μ p).le_topologicalClosure ⟨u,h.smooth,hu,hb⟩
  apply congrArg Prod.fst ((gradientGraph μ p).unique (f,0) m ?_)
  intro v hv
  have e := gradientGraph_test μ p b _ test v hv
  rw [inner_sub_left,real_inner_smul_left] at e
  simp only [inner_zero_left,add_zero,e,sub_add_cancel]


variable (s : Resolution μ p)

theorem mode (i : ℕ) : ∃ u : C(X,ℝ), Strong p (s.b.fn i) u := by
  cases i with
  | zero => exact ⟨_,constant _ s.constant⟩
  | succ i =>
    let u : C(X,ℝ) := ⟨s.φ i,(s.calculus.intrinsic _ (s.smooth i)).1⟩
    have h : Strong p ((s.lam i + 2) • s.b.fn (i+1)) u := by
      refine ⟨s.smooth i,?_⟩
      filter_upwards [Lp.coeFn_smul (s.lam i + 2) (s.b.fn (i+1)),s.version i] with x e v
      rw [e]
      change (s.lam i + 2) * s.b.fn (i+1) x = lap p (s.φ i) x + 2*s.φ i x
      rw [v,s.eigen,add_mul]
    refine ⟨(s.lam i + 2)⁻¹ • u,?_⟩
    have hn : s.lam i + 2 ≠ 0 := (add_pos_of_nonneg_of_pos
      ((s.integration μ).nonneg i) (by norm_num : (0:ℝ) < 2)).ne'
    simpa only [inv_smul_smul₀ hn] using h.smul (s.lam i + 2)⁻¹

include s in
theorem approximate (f : Lp ℝ 2 μ) :
    ∃ (g : ℕ → Lp ℝ 2 μ) (u : ℕ → C(X,ℝ)), Tendsto g atTop (𝓝 f) ∧
      ∀ n, Strong p (g n) (u n) := by
  have finiteSolution (I : Finset ℕ) :
      ∃ u : C(X,ℝ), Strong p (∑ i ∈ I, ⟪s.b.fn i,f⟫_ℝ • s.b.fn i) u := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨_,constant 0 (Lp.coeFn_zero ℝ 2 μ)⟩
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨v,hv⟩ := mode s i
      obtain ⟨w,hw⟩ := ih
      exact ⟨_,(hv.smul _).add hw⟩
  refine ⟨_,fun n => (finiteSolution (Finset.range n)).choose,
    (s.b.complete f).tendsto_sum_nat,fun n => (finiteSolution (Finset.range n)).choose_spec⟩

#print axioms weak
#print axioms approximate
end Strong
end
end Bolza.Green
