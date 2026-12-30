import ZLevel

/-! # Global comparison for the deformed quartic
The geometry and global restriction data are shared by two ways of
specifying the objective on the local chart. -/
namespace Klein.MetricComparison
open Stability Tiles.Triangulation Standard Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 48000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {eig : X → ℝ} {K : X} {model : E → X} {g : ℝ}
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
open QuadraticComparison (Data)


def Variational (a : Data E g) (h : E) (p : ℝ) : Prop :=
  ∃ c : Solution a h, Changed.eigen a.scalar (a.use.harmonic.coeff h) c.w = p

structure Family (M : Type) (eig : X → ℝ) (K : X) (model : E → X)
    (level : Data E (eig K) → E → ℝ → Prop) where
  atlas : Pants.Atlas M K model
  source : Data E (eig K)
  localLevel : ∀ h, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → level source h (eig (model h))
  mode : Sys.FirstMode
  degree : BrouwerDegree E
  surfaces : ∀ x, G ≤ eig x → SpectralSurface.WithRestrictions atlas eig x

abbrev Inputs (M : Type) (eig : X → ℝ) (K : X) (model : E → X) :=
  Family M eig K model HasLevel

abbrev VariationalInputs (M : Type) (eig : X → ℝ) (K : X) (model : E → X) :=
  Family M eig K model Variational

def Inputs.variational (a : Inputs M eig K model) : VariationalInputs M eig K model where
  atlas := a.atlas
  source := a.source
  localLevel h l r := by
    have k := a.localLevel h l r
    obtain ⟨c,_⟩ := id k
    exact ⟨c,k.value r c⟩
  mode := a.mode
  degree := a.degree
  surfaces := a.surfaces

def VariationalInputs.patch (a : VariationalInputs M eig K model) : Patch a.source :=
  fun h l r => Classical.choose (a.localLevel h l r)

def VariationalInputs.previous (a : VariationalInputs M eig K model) :
    QuadraticComparison.Inputs M eig K model where
  atlas := a.atlas
  source := a.source
  deformed := a.patch.deformed (f:=fun h => eig (model h))
    (fun h l r => Classical.choose_spec (a.localLevel h l r))
  mode := a.mode
  degree := a.degree
  surfaces := a.surfaces

def Inputs.comparison (a : Inputs M eig K model) : SpectralSurface.Inputs M μ ν eig K model :=
  a.variational.previous.comparison

#print axioms Inputs.comparison
end
end Klein.MetricComparison
