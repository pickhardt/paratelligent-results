import XAlong
import XSection
/-! The two Fermi derivatives agree with the oriented arclength readout. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

namespace Lifted
variable {g : ℝ} (a : Lifted g) (q : Tube)

theorem border (n : ℕ) (hn : n < 18) (b : Bool) (i : Fin 8) (y : ℝ) (hy : y ∈ Atlas.interval) :
    fderiv ℝ (fun t => a.U q t i) (corePoint n y) (if b then sy else sx) =
    ((Glass.turn (backwards n) * Glass.gauge (path n) y : ℝ):ℂ) *
      chartRead a.P (path n) b i y := by
  obtain ⟨φ,d,r,e,j⟩ := core_chart q n hn
  let f : ℂ → ℂ := fun z => a.P (pathFace n) z i
  let z := pt (pathWall n) y
  let v := unitDir (pathWall n) b y
  let x := corePoint n y
  have u : ‖z‖ < 1 := (Atlas.radius _ _ (abs_le.mpr hy)).trans_lt (by norm_num)
  have h : DifferentiableAt ℝ f z :=
    (PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) i).differentiableAt.comp z
      ((a.charts.at_point (pathFace n) u).differentiableAt (by norm_num))
  have m : HasFDerivAt f (fderiv ℝ f z) (φ x) := by rw [e _ hy]; exact h.hasFDerivAt
  have eq : (fun t => a.U q t i) = f ∘ φ := by
    funext t
    exact congrArg (fun k : Vec => k i) (a.periodic _ _ (q.inside t)
      (place_in _ (r t).1) (r t).2)
  have line : _root_.deriv (f ∘ along z v) 0 = fderiv ℝ f z v :=
    (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z v) (by simp)).deriv
  have sign : Glass.sign (path n) b = 1 := by
    have p := (Gallery.data _ (path_lt n hn)).1.mp (path_bright n hn)
    simp [Glass.sign,Gallery.orient,p]
  have l : (⟨i.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [eq,(m.comp x (d x).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    j y hy b,map_smul,Complex.real_smul,chartRead,dif_pos (path_all n),l,sign,one_mul]
  exact congrArg (fun w : ℂ => ((Glass.turn (backwards n) * Glass.gauge (path n) y : ℝ):ℂ) * w)
    line.symm

#print axioms border
end Lifted
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
