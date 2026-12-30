import EighteenProjective
import EighteenBranchAtlas
import EighteenSphereBasis
import SeventeenCurve

/-! # Differential forms in the centered quintic model

One affine uniformizing germ computes the jets and the Schwarzian.
The same factor t converts covectors to a unit frame and determines
the sheet measure, so the norm and direction use the same basis.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory Filter Topology
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

variable {X : Geo.Moduli}
structure CurveForms (M : Uniformized X) where
  b : ℂ
  c : ℂ
  l : ℂ
  e : ℂ
  fiber : M.Y.f = (Quintic.mk b c l e 0 0 0).eval
  roots : ∀ z, M.Y.f z = 0 → ‖z‖ ≤ 1
  unitRoot : ∃ z, ‖z‖ = 1 ∧ M.Y.f z = 0
  P : JetPair M.ν
  frames : Disk.Frames P M.cover
  unitFrame : ∀ j x, P.w j x = 1
  expansion : Expansion P M.gap
  A : Frame
  C : Change
  compatible : Compatible A C
  orthonormal : Stereo.IsometricPair P
  meas : ∀ i, Measurable (P.u i 0)
  meas₁ : ∀ i, Measurable (P.u i 1)
  t : M.Y.Curve → ℂ
  mt : Measurable (fun p => ‖t p‖)
  regular : ∀ z w, w^2 = M.Y.f z → w ≠ 0 → t (M.Y.aff (z,w)) ≠ 0
  measure : M.ν = Stereo.sheetMeasure t
  atlas : Projective.GermAtlas M.Y.f
  sectionJets : ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 →
    ∃ (Z y : ℂ → ℂ) (g : Projective.Fractional), AnalyticAt ℂ Z z ∧ deriv Z z ≠ 0 ∧
      AnalyticAt ℂ y z ∧ y z = w ∧ (∀ᶠ q in 𝓝 z, y q^2 = M.Y.f q) ∧
      g.c*atlas.Z z z + g.d ≠ 0 ∧ Z =ᶠ[𝓝 z] g.act ∘ atlas.Z z ∧
      ∀ α r, r ≤ 5 → P.u α r (M.Y.aff (z,w)) =
        t (M.Y.aff (z,w))^(r+1) * reframe A (quinticJets (Projective.connection Z) y) α r z

namespace CurveForms
variable {M : Uniformized X} (f : CurveForms M)
include f

theorem germs : AffineGerms f.P f.A f.t f.atlas.S := by
  intro z w h n
  obtain ⟨Z,y,g,a,b,c,e,k,nz,r,j⟩ := f.sectionJets z w h n
  have m : M.Y.f z ≠ 0 := by rw [← h]; exact pow_ne_zero _ n
  exact ⟨Z,y,a,b,c,e,k,f.atlas.consistent z m g nz r,j⟩

theorem forms : Nonempty (SpectralForms M) := by
  letI := M.diffuse
  obtain ⟨T,hT,cT,vals,j⟩ :=
    f.germs.interpolate f.atlas.charts
  have area := Stereo.area_of_sheets f.compatible f.meas f.meas₁ f.t f.mt f.regular
    f.measure f.germs.jets
  have norm := (Stereo.sheets f.t f.mt f.regular f.measure).gram
    f.compatible f.orthonormal f.germs.jets
  exact ⟨⟨f.b,f.c,f.l,f.e,f.fiber,f.roots,f.unitRoot,f.P,f.frames,f.unitFrame,
    f.orthonormal.normalized,f.expansion,area,f.A,f.C,f.compatible,norm,T,hT,cT,vals,j⟩⟩

#print axioms forms
end CurveForms
end
end Bolza.Crossing
