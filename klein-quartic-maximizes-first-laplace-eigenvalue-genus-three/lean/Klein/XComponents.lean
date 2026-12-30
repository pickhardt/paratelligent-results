import XHelmholtz

/-! # The eight solutions on a collar

The chart can be chosen separately at each point of the rectangle.
Only the germ at the point enters the computation of the Laplacian. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

def component (U : StripPoint → Vec) (j : Fin 8) := fun x => U x j

theorem component_smooth {U : StripPoint → Vec} (d : ContDiff ℝ 2 U) (j : Fin 8) :
    ContDiff ℝ 2 (component U j) :=
  (PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) j).contDiff.comp d

theorem component_seam {a : Gallery.Collar g} {U : StripPoint → Vec}
    (k : Seam a U) (j : Fin 8) : Seam a (component U j) := by
  intro r hr
  filter_upwards [k r hr] with x hx
  exact congrArg (fun z : Vec => z j) hx

theorem component_derivative {U : StripPoint → Vec} (d : ContDiff ℝ 2 U)
    (j : Fin 8) (x v : StripPoint) :
    fderiv ℝ (component U j) x v = fderiv ℝ U x v j := by
  let p := PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) j
  have k := p.hasFDerivAt.comp x (d.differentiable (by norm_num) x).hasFDerivAt
  exact congrArg (fun L : StripPoint →L[ℝ] ℂ => L v) k.fderiv

def LocalPullback (a : Gallery.Collar g) (U : StripPoint → Vec)
    (P : Field) (x : StripPoint) : Prop :=
  ∃ (i : Atlas.Face) (φ : StripPoint → ℂ) (ζ : ℂ),
    ContDiffAt ℝ 2 φ x ∧ φ x ∈ Hurwitz.sector ∧
    (ζ = Complex.I ∨ ζ = -Complex.I) ∧
    (∀ᶠ t in 𝓝 x, fderiv ℝ φ t sy = ζ * fderiv ℝ φ t sx) ∧
    ‖fderiv ℝ φ x sx‖^2 = (a.density x.2)^2 * (factor (φ x))^2 ∧
    ∀ᶠ t in 𝓝 x, U t = P i (φ t)

theorem component_helmholtz {P : Field} (e : ChartEquation g P) (t : ChartSmooth P)
    {a : Gallery.Collar g} {U : StripPoint → Vec}
    (k : ∀ s ∈ Set.Icc 0 a.L, ∀ r ∈ Set.Icc 0 a.R, LocalPullback a U P (s,r))
    (j : Fin 8) : Helmholtz a (component U j) := by
  intro s hs r hr
  obtain ⟨i,φ,ζ,d,hz,h,cr,norm,eq⟩ := k s hs r hr
  apply helmholtz_at e t a i j d hz h cr norm
  filter_upwards [eq] with x hx
  exact congrArg (fun z : Vec => z j) hx

def sections {P : Field} (e : ChartEquation g P) (t : ChartSmooth P)
    {a : Gallery.Collar g} {U : StripPoint → Vec} (d : ContDiff ℝ 2 U)
    (k : Seam a U)
    (l : ∀ s ∈ Set.Icc 0 a.L, ∀ r ∈ Set.Icc 0 a.R, LocalPullback a U P (s,r))
    (i : ℕ) : Gallery.Solution a :=
  let j : Fin 8 := ⟨i % 8,Nat.mod_lt _ (by decide)⟩
  solution a (component U j) (component_smooth d j) (component_seam k j)
    (component_helmholtz e t l j)

#print axioms component_derivative
#print axioms component_helmholtz
#print axioms sections
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
