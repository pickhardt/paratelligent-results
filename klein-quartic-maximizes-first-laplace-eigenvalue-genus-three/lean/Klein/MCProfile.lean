import MCMeasure

/-! # Exact layer formula, positivity and energy of the cut profile -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000


open MeasureTheory Set
variable {l : ℕ → ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {lam b : ℝ} {n : ℕ} {W : Weak lam X}

namespace Distance
variable (q : Distance l W μ n b) [IsFiniteMeasure μ]

theorem pos (c : Bool) {f : ℝ → ℝ} (hf : Continuous f) (z : f 0 = 0)
    (u : ∀ x ∈ Ioc (0:ℝ) 0.9, 0 < f x) :
    0 < ∫ x, (f ∘ mask q.r q.side c) x ∂μ := by
  have k : 0 ≤ f ∘ mask q.r q.side c := by
    intro x
    have a := q.range c x
    change 0 ≤ f (mask q.r q.side c x)
    rcases a.1.eq_or_lt with p|p
    · rw [←p,z]
    exact (u _ ⟨p,a.2⟩).le
  rw [integral_pos_iff_support_of_nonneg k (q.integrated c hf)]
  have g : 0 < μ (q.part c) := by
    have h := (q.region c).positive
    rw [← q.size] at h
    by_contra! he
    change 0 < (μ (q.part c)).toReal at h
    rw [le_antisymm he (zero_le _),ENNReal.toReal_zero] at h
    exact lt_irrefl 0 h
  apply lt_of_lt_of_le g (measure_mono_ae ?_)
  filter_upwards [q.positive] with x hx
  intro hs
  change q.side x = c at hs
  change f (mask q.r q.side c x) ≠ 0
  rw [mask,if_pos hs]
  exact (u _ ⟨lt_min hx (by norm_num),min_le_right ..⟩).ne'

theorem integral (c : Bool) {f : ℝ → ℝ} (hf : Continuous f) (z : f 0 = 0) :
    (∫ x, (f ∘ mask q.r q.side c) x ∂μ) =
      (q.region c).area * f 0.9 +
      ∫ t in (0:ℝ)..0.9, (q.region c).feet t * ((f t-f 0.9)*cosh t) := by
  let g : X → ℝ := (q.part c).indicator (fun _ => f 0.9)
  have h : Integrable g μ := (integrable_const _).indicator (q.split c)
  have t : (∫ x, g x ∂μ) = (q.region c).area * f 0.9 := by
    unfold g part
    rw [integral_indicator (q.split c),setIntegral_const,smul_eq_mul,q.size]
  have eq : (f ∘ mask q.r q.side c) - g =
      (q.near c).indicator (fun x => f (q.r x) - f 0.9) := by
    ext x
    by_cases p : q.side x = c
    · by_cases b : q.r x ≤ 0.9
      · simp [g,mask,part,near,p,b,min_eq_left b,Set.indicator]
      · simp [g,mask,part,near,p,b,min_eq_right (not_le.mp b).le,Set.indicator]
    · simp [g,mask,part,near,p,z,Set.indicator]
  have a := congrArg (fun w : X → ℝ => ∫ x, w x ∂μ) eq
  simp only [Pi.sub_apply] at a
  rw [integral_sub (q.integrated c hf) h,t,integral_indicator (q.visible c)] at a
  rw [add_comm,←sub_eq_iff_eq_add, a]
  exact q.layers c (fun t => f t-f 0.9) (hf.sub continuous_const)

def regions (area : μ.real univ = 8*π) (law : ∀ f, W.integral f = ∫ x, f x ∂μ) :
    Regions (l:=l) W n b where
  r := q.r
  nonneg := q.nonneg
  side := q.side
  region := q.region
  area := q.total area
  single := q.single
  markings := q.markings
  coarea c f hf z := (law _).trans (q.integral c hf z)
  positive c f hf z u := by rw [law];exact q.pos c hf z u
  eikonal c f d g hd z h := by
    obtain ⟨a,w⟩ := q.gradient c f d g hd z h
    exact ⟨a,w.trans (q.layers c (fun x => d x ^ 2) (hd.pow 2))⟩

#print axioms regions
end Distance
end
end Klein.Primitive.Lifted
