import HChange
import HChangeRank
import EighteenSphereBasis

/-! # The inverse basis change from the sheet data

The zeroth-order affine expression locates the two section values
in the image of the frame. Their isometry determines its rank
before any spherical area computation.
-/
namespace Bolza.Crossing.Stereo
open ChartTensor MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {Y : Geo.Quintic} {ν : Measure Y.Curve} [NoAtoms ν]
    {P : JetPair ν} {A : Frame} {t : Y.Curve → ℂ}

theorem IsometricPair.nonsingular (iso : IsometricPair P)
    (jets : ∀ z w, w^2 = Y.f z → w ≠ 0 →
      ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
        t (Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z) :
    A.det ≠ 0 := by
  apply det_ne_of_isometric (ν:=ν) (fun p i => P.u i 0 p) iso
  filter_upwards [regular_ae ν] with p hp
  obtain ⟨z,w,h,n,rfl⟩ := hp
  obtain ⟨Γ,y,_,_,e⟩ := jets z w h n
  let v := fun i => quinticJets Γ y i 0 z
  refine ⟨t (Y.aff (z,w)) • v,?_⟩
  rw [Matrix.mulVec_smul]
  funext i
  exact (e i 0 (by decide)).trans (by simp only [Nat.zero_add,pow_one,Pi.smul_apply,
    smul_eq_mul,reframe,v])

theorem IsometricPair.compatible (iso : IsometricPair P)
    (jets : ∀ z w, w^2 = Y.f z → w ≠ 0 →
      ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
        t (Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z) :
    Compatible A (changeOfFrame A) :=
  compatible_changeOfFrame (iso.nonsingular jets)

#print axioms IsometricPair.nonsingular
#print axioms IsometricPair.compatible
end
end Bolza.Crossing.Stereo
