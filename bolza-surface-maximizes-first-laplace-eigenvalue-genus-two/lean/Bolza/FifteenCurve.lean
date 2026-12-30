import FifteenForms
import FifteenWronskian
import FifteenMomentBridge

/-! # The regular part of a compactified quintic

Use the Borel space of the curve itself. The two sections in a unit
frame are expressed in a single basis at all regular points. At each
point one scalar converts the coordinate covariant jets to unit jets.
Only orders through five occur in this conversion. -/
namespace Bolza.Crossing
open ChartTensor MeasureTheory Filter Topology
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

scoped instance curveBorel (Y : Geo.Quintic) : MeasurableSpace Y.Curve := borel Y.Curve

theorem regular_ae {Y : Geo.Quintic} (ν : Measure Y.Curve) [NoAtoms ν] :
    ∀ᵐ p ∂ν, ∃ z w : ℂ, w^2 = Y.f z ∧ w ≠ 0 ∧ p = Y.aff (z,w) := by
  let S := {z | Y.f z = 0}
  have fs : S.Finite := (Y.horner.count Y.simple).1
  have exc := (fs.image (fun z => Y.aff (z,0))).insert none
  apply ae_iff.mpr
  apply measure_mono_null _ (exc.measure_zero ν)
  rintro (_|⟨⟨z,w⟩,h⟩) hp
  · exact Set.mem_insert _ _
  · change w^2 = Y.f z at h
    have he := Y.aff_eq (z,w) h
    by_cases hw : w = 0
    · apply Set.mem_insert_of_mem
      exact ⟨z,by change Y.f z = 0; rw [← h,hw]; norm_num,by rw [← hw]; exact he⟩
    · exact False.elim (hp ⟨z,w,h,hw,he.symm⟩)

abbrev Frame := Matrix (Fin 2) (Fin 2) ℂ
def coordinates (v : Fin 2 → ℂ) : Pair ℂ := vec (v 0) (v 1)

/-- The matrix changes the pair of sections. The linear map C changes
coordinates of a linear combination of those sections. -/
def Compatible (A : Frame) (C : Change) : Prop :=
  ∀ v : Fin 2 → ℂ, monic C (coordinates (A.mulVec v)) = coordinates v

theorem Compatible.onto {A : Frame} {C : Change} (h : Compatible A C) :
    Function.Surjective (monic C) := by
  intro x
  let v : Fin 2 → ℂ := fun i => if i = 0 then x false else x true
  refine ⟨_, (h v).trans ?_⟩
  funext i
  cases i <;> simp [coordinates, vec, v]

variable {Y : Geo.Quintic} {ν : Measure Y.Curve}
    (P : JetPair ν) (A : Frame) (C : Change) (T : Polynomial ℂ)

def liftAt (p : Y.Curve) : Pair ℂ := vec (P.u 0 0 p) (P.u 1 0 p)

def LocalJets : Prop :=
  ∀ z w : ℂ, w^2 = Y.f z → w ≠ 0 →
    ∃ (Γ y : ℂ → ℂ) (t : ℂ), y z = w ∧ AnalyticAt ℂ Γ z ∧ AnalyticAt ℂ y z ∧
      (∀ᶠ q in 𝓝 z, y q ^ 2 = Y.f q) ∧
      (∀ᶠ q in 𝓝 z, Y.f q ^ 2 * (deriv Γ q - Γ q ^ 2/2) = T.eval q) ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) = t^(r+1) * reframe A (quinticJets Γ y) α r z

theorem basis_conversion (compat : Compatible A C) {z w t : ℂ} {Γ y : ℂ → ℂ}
    (jet : ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
      t^(r+1) * reframe A (quinticJets Γ y) α r z) :
    monic C (liftAt P (Y.aff (z,w))) = vec (t/y z) (t*z/y z) := by
  let v : Fin 2 → ℂ := fun i => quinticJets Γ y i 0 z
  have h : liftAt P (Y.aff (z,w)) = coordinates (A.mulVec (t • v)) := by
    rw [Matrix.mulVec_smul]
    simp only [liftAt, coordinates, jet 0 0 (by decide), jet 1 0 (by decide), Nat.zero_add, pow_one,
      Pi.smul_apply, smul_eq_mul, reframe, v]
  rw [h,compat]
  simp [coordinates, v, quinticJets, Bracket.D, div_eq_mul_inv, mul_assoc]

#print axioms regular_ae
#print axioms basis_conversion
end
end Bolza.Crossing
