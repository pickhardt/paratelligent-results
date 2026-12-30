import MCDual
import HTForm
/-! # Distances on the actual area space -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000


open MeasureTheory Set
variable {l : ℕ → ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {lam b : ℝ} {n : ℕ} {W : Weak lam X}

/-- The feet law describes the pushforward on the untruncated collar.
The derivative law is the squared-gradient identity before coarea. -/
structure Distance (l : ℕ → ℝ) (W : Weak lam X) (μ : Measure X) (n : ℕ) (b : ℝ) where
  r : X → ℝ
  nonneg : ∀ x, 0 ≤ r x
  positive : ∀ᵐ x ∂μ, 0 < r x
  measurable : Measurable r
  side : X → Bool
  split : ∀ c, MeasurableSet {x | side x = c}
  region : Bool → Component n b
  size : ∀ c, μ.real {x | side x = c} = (region c).area
  single : n=1 → ∀ c, (region c).count = 1
  markings : n=1 → ∀ c, (region c).genus = 1 → Nonempty (PrimitivePairs l b)
  layers : ∀ c, ∀ f : ℝ → ℝ, Continuous f →
    (∫ x in {x | side x = c ∧ r x ≤ 0.9}, f (r x) ∂μ) =
      ∫ t in (0:ℝ)..0.9, (region c).feet t * (f t * cosh t)
  gradient : ∀ c, ∀ f d : ℝ → ℝ, (∀ s, HasDerivAt f (d s) s) → Continuous d → f 0 = 0 → d 0.9 = 0 →
    W.domain (f ∘ mask r side c) ∧
    W.energy (f ∘ mask r side c) = ∫ x in {x | side x = c ∧ r x ≤ 0.9}, d (r x)^2 ∂μ

namespace Distance
variable (q : Distance l W μ n b)

def part (c : Bool) := {x | q.side x = c}
def near (c : Bool) := {x | q.side x = c ∧ q.r x ≤ 0.9}

theorem visible (c : Bool) : MeasurableSet (q.near c) :=
  (q.split c).inter (measurableSet_le q.measurable measurable_const)

theorem meas (c : Bool) : Measurable (mask q.r q.side c) :=
  (q.measurable.min measurable_const).ite (q.split c) measurable_const

theorem range (c : Bool) (x : X) : mask q.r q.side c x ∈ Icc (0:ℝ) 0.9 := by
  unfold mask
  split
  · exact ⟨le_min (q.nonneg x) (by norm_num),min_le_right ..⟩
  · norm_num

variable [IsFiniteMeasure μ]

theorem total (area : μ.real univ = 8*π) :
    (q.region false).area + (q.region true).area = 8*π := by
  have d : Disjoint (q.part false) (q.part true) := by
    rw [Set.disjoint_left]
    exact fun x u v => Bool.false_ne_true ((show q.side x = false from u).symm.trans v)
  have e : q.part false ∪ q.part true = univ := by
    ext x; cases h : q.side x <;> simp [part,h]
  rw [← q.size,← q.size]
  change μ.real (q.part false) + μ.real (q.part true) = _
  rw [← measureReal_union d (q.split true),e,area]

theorem integrated (c : Bool) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (f ∘ mask q.r q.side c) μ := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=0.9)).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const C).mono' (hf.measurable.comp (q.meas c)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => h _ (q.range c x))

#print axioms total
end Distance
end
end Klein.Primitive.Lifted
