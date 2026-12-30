import VFace

/-! Each labelled trial field is a polynomial in z and its conjugate.
The constant unitary on a face commutes with its two coordinate
derivatives and with the Euclidean derivative normal to a wall. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open Atlas
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

def trialField (i : Atlas.Face) (z : ℂ) : Vec := Atlas.carrier i (F z)

private def transport (n : Atlas.Face) : Vec →L[ℝ] Vec :=
  (Atlas.carrier n).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem waveSmooth (v : Vec) (k l : ℕ) :
    ContDiff ℝ 2 (fun z : ℂ => (Jet.mon z k l).value • v) := by
  simp only [Jet.val]
  have a : ContDiff ℝ 2 (fun z : ℂ => z) := contDiff_id
  have b : ContDiff ℝ 2 (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  exact ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).contDiff.comp
    ((a.pow k).mul (b.pow l))

theorem columnSmooth : ContDiff ℝ 2 F := by
  unfold F poly
  refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => ?_))
  exact ContDiff.const_smul _ (ContDiff.const_smul _
    ((waveSmooth (mode false i) _ _).add (waveSmooth (mode true i) _ _)))

theorem trialSmooth (i : Atlas.Face) : ContDiff ℝ 2 (trialField i) :=
  (transport i).contDiff.comp columnSmooth

theorem firstLine (n : Atlas.Face) (z : ℂ) (i : Bool) :
    partialLine i (trialField n) z = Atlas.carrier n (partialLine i F z) := by
  have d := differentiate z i Jet.value (fun f => f.first i) (fun k l => Jet.first_line z k l i)
  rw [true_first]
  exact ((transport n).hasFDerivAt.comp_hasDerivAt 0 d).deriv

theorem secondLine (n : Atlas.Face) (z : ℂ) (i j : Bool) :
    partialLine j (partialLine i (trialField n)) z =
      Atlas.carrier n (partialLine j (partialLine i F) z) := by
  have e : partialLine i (trialField n) = fun w => Atlas.carrier n (partialLine i F w) :=
    funext (fun w => firstLine n w i)
  rw [e,true_second,true_first]
  have d := differentiate z j (fun f => f.first i) (fun f => f.second i j)
    (fun k l => Jet.second_line z k l i j)
  exact ((transport n).hasFDerivAt.comp_hasDerivAt 0 d).deriv

theorem normalLine (n : Atlas.Face) (s : Atlas.Wall) (y : ℝ) :
    _root_.deriv (fun t => trialField n (along (pt s y) (dir s y) t)) 0 =
      Atlas.carrier n (Atlas.sample s true y) := by
  let f := fun t => F (along (pt s y) (dir s y) t)
  have d : DifferentiableAt ℝ f 0 :=
    (columnSmooth.differentiable (by norm_num) _).comp 0
      (Jet.affine (pt s y) (dir s y)).differentiableAt
  have e : _root_.deriv f 0 = Atlas.sample s true y := by
    ext j
    let p := (PiLp.proj 2 (fun _ : Fin 8 => ℂ) j : Vec →L[ℂ] ℂ).restrictScalars ℝ
    exact (p.hasFDerivAt.comp_hasDerivAt 0 d.hasDerivAt).deriv.symm
  rw [←e]
  exact ((transport n).hasFDerivAt.comp_hasDerivAt 0 d.hasDerivAt).deriv

#print axioms trialSmooth
#print axioms firstLine
#print axioms secondLine
#print axioms normalLine
end
end Klein.Stability.Tiles.Triangulation.Standard
