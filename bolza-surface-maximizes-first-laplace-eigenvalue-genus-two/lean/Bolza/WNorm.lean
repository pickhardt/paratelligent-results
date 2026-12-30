import WNormTrace
import ProjSector

/-! # Norm and Gram identities for the Beltrami triple on the spectral surface

The raw normalization uses only the reference weights and their
symmetries. These identities are independent of the hypotheses
on the scalar trial functions in the gradient comparison. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Mirrors Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 19000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (b : MirrorGerm p q.orbit.mirrors) (w : Weights ν)

omit [CompactSpace X] in
theorem weight_law (law : WeightLaw b w) :
    Weight.Law (area ν) q.orbit.mirrors.g (fun i x => w i x) := by
  intro i
  filter_upwards [law i] with x hx
  refine ⟨star (b.phase i x)^2,?_,hx⟩
  rw [norm_pow,norm_star,b.unit,one_pow]

omit [CompactSpace X] in
theorem weight_base (h : SectorWeights q w) :
    Weight.OnBase (triangleAtlas ν q.res q.lengths q.orbit charts) w := by
  filter_upwards [h] with z hz
  obtain ⟨r,hr,hq⟩ := hz
  change (∑ i, ‖w i (q.orbit.mirrors.act (q.orbit.word 0)
    (p q.orbit.center (Triangle.cpx z)))‖^2) = _
  rw [q.local_value]
  simp only [hq,norm_mul,norm_pow,hr.1,one_pow,one_mul]

omit [CompactSpace X] in
theorem weight_unit (h : SectorWeights q w) (law : WeightLaw b w) (i : Fin 3) :
    (∫ x, ‖w i x‖^2 ∂area ν) = 1 := by
  have test := Cert.allVerified
  rw [Bool.and_eq_true] at test
  exact Weight.unit (triangleAtlas ν q.res q.lengths q.orbit charts) w q.reaches
    (weight_law q b w law) (weight_base q w h) test.2 i

omit [CompactSpace X] in
theorem weight_sup (h : SectorWeights q w) (law : WeightLaw b w) (i : Fin 3) :
    ‖w i‖ ≤ 0.5349 :=
  Weight.upper (triangleAtlas ν q.res q.lengths q.orbit charts) w q.reaches
    (weight_law q b w law) (weight_base q w h) i

omit [CompactSpace X] in
theorem weight_gram (h : SectorWeights q w) (law : WeightLaw b w) (i j : Fin 3) :
    (∫ x, star (w i x) * w j x ∂area ν) = if i = j then 1 else 0 :=
  (weight_law q b w law).gram q.orbit.mirrors.mp (weight_unit q b w h law) i j

omit [CompactSpace X] in
theorem weight_orthonormal (law : WeightLaw b w)
    (norm : ∀ i, (∫ x, ‖w i x‖^2 ∂area ν) = 1)
    (v : Fin 3 → Lp ℂ 2 (area ν)) (hv : ∀ i, (v i : X → ℂ) =ᵐ[area ν] w i) :
    Orthonormal ℂ v :=
  (weight_law q b w law).orthonormal q.orbit.mirrors.mp norm v hv

#print axioms weight_law
#print axioms weight_unit
#print axioms weight_sup
#print axioms weight_gram
#print axioms weight_orthonormal
end
end Bolza.Quasi.Surface
