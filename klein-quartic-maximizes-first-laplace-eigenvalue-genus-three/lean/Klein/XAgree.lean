import NTRadius
import XContinuity
import XCommon

/-! # From the stored traces to the directional derivative

First recover the continuous scalar traces on the closed intervals.
Their signed normal uses the outward convention of the bright bank.
The wall-dependent correction converts it to the normal obtained by
turning the tangent by a quarter turn. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Gallery Klein.Column
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
attribute [local instance] sides_full

private theorem tangent_direction (s : Wall) (y : ℝ) :
    -Complex.I * dir s y = unitDir s false y := by
  have e : dir s y = Complex.I * unitDir s false y := by
    fin_cases s <;> simp [dir,unitDir,Slice.mirror,Slice.straight,Slice.line,Slice.rotate,
      Slice.circular,Slice.arc,mul_comm,mul_left_comm,mul_assoc]
    rw [←mul_assoc,Complex.I_mul_I,neg_one_mul]
  rw [e,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

private def turn (b : Fin 36) (n : Bool) : ℝ :=
  if (port b).2 && n then -1 else 1

private theorem turn_eq (b : Fin 36) (n : Bool) :
    (turn b n : ℂ) = Glass.sign b n := by
  cases n <;> cases e : (tile b).2.sign <;> simp [turn,port_sign,Glass.sign,orient,e]

private theorem stored {c : Coding} {w : Bulk} {Q : RealField}
    (h : ∀ i, ContDiff ℝ 2 (Q i)) (j : HasJet Q (c.graph.jet w)) (n r : Bool) (p : Sides) :
    edgeRep (rawDeriv c n r w) p =
      if n then bankField Q r true p else
        tangential (Q (bankFace p r)) (segments.wall p) (segments.y p) := by
  cases n
  · exact congrFun (edgeRep_eq _ (tangent_cont Q h r) (j.tangent r)) p
  · refine congrFun (edgeRep_eq _ (bank_cont Q h r true) ?_) p
    cases r
    · exact j.left true
    · exact j.right true

private theorem signed_at {c : Coding} {w : Bulk} {Q : RealField}
    (h : ∀ i, ContDiff ℝ 2 (Q i)) (j : HasJet Q (c.graph.jet w))
    (b : Fin 36) (n : Bool) {y : ℝ} (hy : y ∈ Atlas.interval) :
    signedSide n (rawDeriv c n (port b).2 w) (onPort b y) =
      Glass.gauge b y * turn b n * _root_.deriv
        (Q (faceOf b) ∘ along (pt (Glass.wallAt b) y) (unitDir (Glass.wallAt b) n y)) 0 := by
  have m : bankFace (onPort b y) (port b).2 = faceOf b := by
    rw [onPort_val b hy]
    exact port_tile b
  have e : segments.wall (onPort b y) = Glass.wallAt b := rfl
  have a : segments.y (onPort b y) = y := by rw [onPort_val b hy]; rfl
  change adjust n (Glass.wallAt b) * edgeRep (rawDeriv c n (port b).2 w) (onPort b y) = _
  rw [stored h j]
  unfold bankField
  rw [m,e,a]
  cases n
  · rw [← tangent_direction]
    simp [adjust,tangential,turn,Glass.gauge,Function.comp_def]
  · change adjust true (Glass.wallAt b) * reverse ((port b).2 && true)
      (Atlas.scale (Glass.wallAt b) y * _root_.deriv
        (Q (faceOf b) ∘ along (pt (Glass.wallAt b) y) (dir (Glass.wallAt b) y)) 0) = _
    cases r : (port b).2 <;> by_cases s : Glass.wallAt b = 0 <;>
      simp [adjust,turn,reverse,r,s,Atlas.scale,Glass.gauge,dir,unitDir]

private theorem coord_deriv {f : ℂ → Vec} {z : ℂ} (h : DifferentiableAt ℝ f z)
    (j : Fin 16) {q : ℂ → ℝ} (a : ∀ x : ℂ, ‖x‖ < 0.4 → q x = takeCoord j (f x))
    (r : ‖z‖ < 0.4) (v : ℂ) :
    _root_.deriv (q ∘ along z v) 0 =
      takeCoord j (_root_.deriv (f ∘ along z v) 0) := by
  refine Eq.trans ?_ (take_line j h v).symm
  apply Filter.EventuallyEq.deriv_eq
  have e : ‖along z v 0‖ < 0.4 := by simpa [along] using r
  filter_upwards [(Jet.affine z v).continuousAt.norm.eventually (gt_mem_nhds e)] with t ht
  exact a _ ht

private theorem as_vector {c : Coding} {w : ColumnSpace Bulk} {P : Field}
    (d : SmoothChart c w P) (t : ChartSmooth P) (b : Fin 36) (n : Bool)
    {y : ℝ} (hy : y ∈ Atlas.interval) :
    framed c n (port b).2 w (onPort b y) =
      (Glass.gauge b y * turn b n) • _root_.deriv
        (P (faceOf b) ∘ along (pt (Glass.wallAt b) y) (unitDir (Glass.wallAt b) n y)) 0 := by
  apply assemble_ext
  intro j
  obtain ⟨Q,h,a,e⟩ := d j
  have r : ‖pt (Glass.wallAt b) y‖ < 0.4 :=
    (Glass.pointRadius (Glass.wallAt b) y (abs_le.mpr hy)).trans_lt (by norm_num)
  have l := (t.at_point (faceOf b) (r.trans (by norm_num : (0.4 : ℝ) < 1))).differentiableAt
    (by norm_num)
  rw [framed,take_join,map_smul,smul_eq_mul,LinearMap.comp_apply,signed_at h a b n hy,
    coord_deriv l j (e (faceOf b)) r]

theorem agrees {c : Coding} {w : ColumnSpace Bulk} {P : Field}
    (d : SmoothChart c w P) (t : ChartSmooth P) (b : Fin 36) (n : Bool)
    (i : Fin 8) {y : ℝ} (hy : y ∈ Atlas.interval) :
    framed c n (port b).2 w (onPort b y) i = Glass.gauge b y * chartRead P b n i y := by
  let z := pt (Glass.wallAt b) y
  let v := unitDir (Glass.wallAt b) n y
  have r : ‖z‖ < 1 := (Atlas.radius (Glass.wallAt b) y (abs_le.mpr hy)).trans_lt (by norm_num)
  have l := (t.at_point (faceOf b) r).differentiableAt (by norm_num)
  have k := (l.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z v) (by simp)).differentiableAt
  let p := PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) i
  have a : _root_.deriv ((fun z => P (faceOf b) z i) ∘ along z v) 0 =
      (_root_.deriv (P (faceOf b) ∘ along z v) 0) i :=
    (p.hasFDerivAt.comp_hasDerivAt 0 k.hasDerivAt).deriv
  have e : (⟨i.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [as_vector d t b n hy,PiLp.smul_apply,Complex.real_smul,Complex.ofReal_mul,turn_eq,
    chartRead,dif_pos b.isLt,e,a,mul_assoc]

#print axioms agrees
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
