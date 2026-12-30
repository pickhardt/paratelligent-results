import GWeakContinuous
import GSplitGraph
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Absolute value contraction on the chart gradient graph

The smooth regularizations √(t²+ε²) have derivative bounded by one and
approximate |t| uniformly. Consequently the closure of the graph energy
epigraph contains the pair (|u|, ‖du‖). This form of the contraction
suffices to test the weak resolvent, without a compactness argument.
-/
namespace Bolza.Green
open MeasureTheory Quasi.Surface
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private def soft (ε x : ℝ) := Real.sqrt (x^2 + ε^2)

private theorem soft_pos {ε : ℝ} (he : 0 < ε) (x : ℝ) : 0 < soft ε x :=
  Real.sqrt_pos.2 (by positivity)

private theorem soft_ge (ε x : ℝ) : |x| ≤ soft ε x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem soft_le {ε : ℝ} (he : 0 < ε) (x : ℝ) : soft ε x ≤ |x| + ε := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) he.le]⟩

private theorem soft_deriv {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    HasDerivAt (soft ε) (x / soft ε x) x := by
  have h := (((hasDerivAt_id' x).pow 2).add_const (ε^2)).sqrt
    (by positivity)
  norm_num at h
  convert h using 1
  change x / soft ε x = 2 * x / (2 * soft ε x)
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {X : Type} {p : X → ℂ → X} {f : X → ℝ}

private theorem soft_c2 {ε : ℝ} (he : 0 < ε) (h : C2 p f) : C2 p (soft ε ∘ f) := by
  intro x
  exact (((h x).pow 2).add contDiffAt_const).sqrt
    (by positivity)

private theorem soft_grad {ε : ℝ} (he : 0 < ε) (h : C2 p f)
    (center : ∀ y, p y 0 = y) (x : X) :
    grad p (soft ε ∘ f) x = (f x / soft ε (f x)) • grad p f x := by
  have a := (soft_deriv he (chart p f x 0)).comp_hasFDerivAt 0 (h.cOne x).2
  have b := ((soft_c2 he h).cOne x).2.unique a
  rw [show chart p f x 0 = f x by simp [chart,Tube.scaled,center]] at b
  apply ext_inner_right ℝ
  intro z
  rw [real_inner_smul_left]
  exact congrArg (fun M : ℂ →L[ℝ] ℝ => M z) b

variable [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem soft_mem {ε : ℝ} (he : 0 < ε) {u : Lp ℝ 2 μ}
    (hu : (u : X → ℝ) =ᵐ[μ] f) : MemLp (soft ε ∘ f) 2 μ := by
  have h : MemLp f 2 μ := (Lp.memLp u).ae_eq hu
  have c : Continuous (soft ε) := continuous_iff_continuousAt.mpr
    fun x => (soft_deriv he x).continuousAt
  refine (h.norm.add (memLp_const ε)).mono' (c.comp_aestronglyMeasurable h.1) ?_
  apply ae_of_all
  intro x
  change ‖soft ε (f x)‖ ≤ ‖f x‖ + ε
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (soft_pos he _)]
  exact soft_le he _

omit [MeasurableSpace X] [IsFiniteMeasure μ] in
private theorem soft_grad_norm {ε : ℝ} (he : 0 < ε) (h : C2 p f)
    (center : ∀ y, p y 0 = y) (x : X) :
    ‖grad p (soft ε ∘ f) x‖ ≤ ‖grad p f x‖ := by
  rw [soft_grad he h center,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_pos (soft_pos he _)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (soft_pos he _)).mpr (soft_ge _ _))

omit [IsFiniteMeasure μ] in
private theorem soft_grad_mem {ε : ℝ} (he : 0 < ε) (h : C2 p f)
    (center : ∀ y, p y 0 = y) {u : Lp ℝ 2 μ} {b : Lp ℂ 2 μ}
    (hu : (u : X → ℝ) =ᵐ[μ] f) (hb : (b : X → ℂ) =ᵐ[μ] grad p f) :
    MemLp (grad p (soft ε ∘ f)) 2 μ := by
  have c : Continuous (fun t => t / soft ε t) := continuous_id.div
    (continuous_iff_continuousAt.mpr fun t => (soft_deriv he t).continuousAt)
    fun t => (soft_pos he t).ne'
  have fm : MemLp f 2 μ := (Lp.memLp u).ae_eq hu
  have gm : MemLp (grad p f) 2 μ := (Lp.memLp b).ae_eq hb
  refine gm.mono ?_ (ae_of_all _ (soft_grad_norm he h center))
  exact ((c.comp_aestronglyMeasurable fm.1).smul gm.1).congr
    (ae_of_all _ fun x => (soft_grad he h center x).symm)


variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] (p : X → ℂ → X)

local notation "j" => ContinuousMap.toLp 2 μ ℝ

private theorem soft_approx (center : ∀ y, p y 0 = y)
    {v : Lp ℝ 2 μ × Lp ℂ 2 μ} (m : v ∈ smoothPairs μ p) :
    (|v.1|,‖v.2‖) ∈ closure (gradientGraph μ p).energySet := by
  rcases m with ⟨f,h,hf,hg⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨ε,he,small⟩ := exists_pos_mul_lt hδ ‖j (1:C(X,ℝ))‖
  let u := (soft_mem μ he hf).toLp _
  let b := (soft_grad_mem μ he h center hf hg).toLp _
  have hu : (u : X → ℝ) =ᵐ[μ] soft ε ∘ f := MemLp.coeFn_toLp _
  have hb : (b : X → ℂ) =ᵐ[μ] grad p (soft ε ∘ f) := MemLp.coeFn_toLp _
  refine ⟨(u,‖v.2‖), ⟨b,(smoothPairs μ p).le_topologicalClosure
    ⟨soft ε ∘ f,soft_c2 he h,hu,hb⟩,?_⟩,?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hb,hg] with x e d
    rw [e,d]
    exact soft_grad_norm he h center x
  · have hbound : ‖|v.1| - u‖ ≤ ‖ε • j (1:C(X,ℝ))‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub |v.1| u,Lp.coeFn_abs v.1,hf,hu,
        Lp.coeFn_smul ε (j (1:C(X,ℝ))),ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (1:C(X,ℝ))]
        with x a d e k r s
      rw [a,r]
      change ‖(|v.1| : Lp ℝ 2 μ) x - u x‖ ≤ ‖ε * (j (1:C(X,ℝ))) x‖
      rw [d,e,k,s,ContinuousMap.one_apply,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
      simp only [Function.comp_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [soft_ge ε (f x)],by linarith [soft_le he (f x)]⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_comm] at hbound
    rw [Prod.dist_eq]
    exact max_lt (by rw [dist_eq_norm]; exact hbound.trans_lt small) (by simpa using hδ)

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ] in
private theorem abs_continuous : Continuous (fun v : Lp ℝ 2 μ × Lp ℂ 2 μ => (|v.1|,‖v.2‖)) := by
  have hab : LipschitzWith 1 (fun u : Lp ℝ 2 μ => |u|) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub |u| |v|,Lp.coeFn_sub u v,Lp.coeFn_abs u,Lp.coeFn_abs v]
      with x a b c d
    rw [a,b]
    change ‖(|u| : Lp ℝ 2 μ) x - (|v| : Lp ℝ 2 μ) x‖ ≤ ‖u x - v x‖
    rw [c,d,Real.norm_eq_abs,Real.norm_eq_abs]
    exact abs_abs_sub_abs_le_abs_sub _ _
  exact (hab.continuous.comp continuous_fst).prodMk continuous_snd.norm

theorem gradientGraph_domain (center : ∀ y, p y 0 = y)
    (regular : ∀ f : C(X,ℝ), ∃ u : C(X,ℝ), j u = ((gradientGraph μ p).solve (j f,0)).1) :
    (gradientGraph μ p).Domain := by
  refine ⟨gradientGraph_const μ p,?_,regular⟩
  intro f b h
  have eq : j (WeakGraph.absolute f) = |j f| := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (WeakGraph.absolute f),
      Lp.coeFn_abs (j f),ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ f] with x a c d
    exact a.trans ((congrArg abs d.symm).trans c.symm)
  rw [eq]
  have result := map_mem_closure (abs_continuous μ) (x:=(j f,b)) (s:=(smoothPairs μ p : Set (Lp ℝ 2 μ × Lp ℂ 2 μ)))
    h (t:=closure (gradientGraph μ p).energySet) (fun _ m => soft_approx μ p center m)
  rw [closure_closure] at result
  exact result

#print axioms gradientGraph_domain
end
end Bolza.Green
