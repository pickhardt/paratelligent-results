import ZInputs

/-! An upper estimate suffices on the local chart. In particular we
need no density theorem in the reverse direction. -/
namespace Klein.MetricComparison
open Stability Tiles.Triangulation Standard Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 48000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ}
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
open QuadraticComparison (Data)

def Upper (a : Data E g) (h : E) (p : ℝ) : Prop :=
  ∃ c : Solution a h, p ≤ Changed.eigen a.scalar (a.use.harmonic.coeff h) c.w

def ofUpper (a : Data E g) (f : E → ℝ)
    (q : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → Upper a h (f h)) :
    a.use.Deformed f := by
  let d : Patch a := fun h l r => Classical.choose (q h l r)
  refine ⟨fun h l r => (d h l r).solver (a.use.harmonic.continuous h) (small a h r),?_⟩
  intro h l r v hv hz hp
  have e : f h ≤ Changed.eigen a.scalar (a.use.harmonic.coeff h) (d h l r).w :=
    Classical.choose_spec (q h l r)
  exact e.trans ((d h l r).rayleigh (a.use.harmonic.continuous h) (small a h r) v hv hz hp)

#print axioms ofUpper
end
end Klein.MetricComparison
