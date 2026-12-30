import APathFeet
import APathForm

/-! # Normal exponential maps give the distance data
Two boundary measures and the stopping times of their rays determine
the layer densities. No positivity almost everywhere, integral against
a profile, or energy of a composed profile is prescribed. -/
namespace Klein.Primitive.Lifted
open MeasureTheory Real Filter Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {l : ℕ → ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {lam b : ℝ} {n : ℕ} {W : Weak lam X}

theorem Rays.strict (R : Rays b) : ∀ᵐ p ∂R.area, 0 < p.1 := by
  letI := R.finite
  unfold area
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_restrict_of_ae
  unfold cylinder
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact Eventually.of_forall fun _ => ht.1

structure NormalMap (l : ℕ → ℝ) (W : Weak lam X) (μ : Measure X) (n : ℕ) (b : ℝ) where
  r : X → ℝ
  nonneg : ∀ x, 0 ≤ r x
  measurable : Measurable r
  side : X → Bool
  split : ∀ c, MeasurableSet {x | side x = c}
  genus : Bool → ℕ
  count : Bool → ℕ
  gb : ∀ c, μ.real {x | side x = c} = 2*π*((n:ℝ) + 2*((genus c:ℝ) - count c))
  size : ∀ c, 0 < μ.real {x | side x = c}
  single : n=1 → ∀ c, count c = 1
  markings : n=1 → ∀ c, genus c = 1 → Nonempty (Short.PrimitivePairs l b)
  rays : Bool → Rays b
  point : Bool → ℝ × ℝ → X
  proj : ∀ c, Measurable (point c)
  area : ∀ c, Measure.map (point c) (rays c).area = μ.restrict {x | side x = c ∧ r x ≤ 0.9}
  radial : ∀ c, ∀ᵐ p ∂(rays c).area, r (point c p) = p.1
  form : LocalForm W μ
  domain : ∀ c, W.domain (mask r side c)
  unit : ∀ c, ∀ᵐ x ∂μ, side x = c → 0 < r x → r x < 0.9 →
    form.density (mask r side c) x = 1

namespace NormalMap
variable (M : NormalMap l W μ n b)

theorem positive : ∀ᵐ x ∂μ, 0 < M.r x := by
  have pos (c : Bool) : ∀ᵐ x ∂μ, M.side x = c ∧ M.r x ≤ 0.9 → 0 < M.r x := by
    have h : MeasurableSet {x | M.side x = c ∧ M.r x ≤ 0.9} :=
      (M.split c).inter (measurableSet_le M.measurable measurable_const)
    apply (ae_restrict_iff' (μ:=μ) (p:=fun x => 0 < M.r x) h).mp
    rw [← M.area]
    apply (ae_map_iff (p:=fun x => 0 < M.r x) (M.proj c).aemeasurable
      (measurableSet_lt measurable_const M.measurable)).mpr
    filter_upwards [M.radial c,(M.rays c).strict] with p e t
    exact t.trans_eq e.symm
  filter_upwards [pos true,pos false] with x g h
  by_cases v : M.r x ≤ 0.9
  · cases s : M.side x
    · exact h ⟨s,v⟩
    · exact g ⟨s,v⟩
  exact lt_trans (by norm_num : (0:ℝ)<0.9) (lt_of_not_ge v)

def region (c : Bool) : Component n b where
  genus := M.genus c
  count := M.count c
  area := μ.real {x | M.side x = c}
  gb := M.gb c
  positive := M.size c
  feet := (M.rays c).feet
  meas := (M.rays c).antitone.intervalIntegrable
  valid t _ := (M.rays c).bounds t

theorem layers (c : Bool) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in {x | M.side x = c ∧ M.r x ≤ 0.9}, f (M.r x) ∂μ) =
      ∫ t in (0:ℝ)..0.9, (M.region c).feet t * (f t * cosh t) := by
  rw [← M.area]
  change (∫ x, (f ∘ M.r) x ∂Measure.map (M.point c) (M.rays c).area) = _
  rw [integral_map (M.proj c).aemeasurable
    (hf.measurable.comp M.measurable).aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) ((M.rays c).formula f hf)
  filter_upwards [M.radial c] with p h
  exact congrArg f h

def distance : Distance l W μ n b where
  r := M.r
  nonneg := M.nonneg
  positive := M.positive
  measurable := M.measurable
  side := M.side
  split := M.split
  region := M.region
  size _ := rfl
  single := M.single
  markings := M.markings
  layers := M.layers
  gradient c f d h k _ e := M.form.gradient M.nonneg M.measurable (M.split c) M.positive
    (M.domain c) (M.unit c) f d h k e

#print axioms distance
end NormalMap
end
end Klein.Primitive.Lifted
