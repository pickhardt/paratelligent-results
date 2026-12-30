import UPlace
import RSeparation

/-! # Transferring a disk point into the reference sector
Choose one chamber lift containing the point up to deck equivalence.
The inverse change of coordinates acts on the whole disk. Its
orientation is fixed, and the metric scaling is valid everywhere,
even when the chosen point lies on an edge or a vertex. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Atlas Hurwitz DeckFrame Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 36000

structure Transfer (z : ℂ) where
  i : Face
  T : ℂ → ℂ
  ε : ℝ
  eps : ε = 1 ∨ ε = -1
  hits : T z ∈ Hurwitz.sector
  maps : ∀ w, ‖w‖ < 1 → ‖T w‖ < 1
  relates : ∀ w, ‖w‖ < 1 → Related gamma w (place i (T w))
  smooth : ∀ w, ‖w‖ < 1 → ContDiffAt ℝ 2 T w
  conformal : ∀ w, ‖w‖ < 1 → ∀ v, fderiv ℝ T w (Complex.I * v) =
    ε • (Complex.I * fderiv ℝ T w v)
  metric : ∀ w, ‖w‖ < 1 → ∀ v, ‖fderiv ℝ T w v‖ * factor w = factor (T w) * ‖v‖

private theorem right_inverse (p : Motion) :
    ∃ q : Motion, ∀ w, ‖w‖ < 1 → p.atZ (q.atZ w) = w := by
  let a := -(conj p.phase * p.origin)
  have ha : ‖a‖ < 1 := by simp [a,p.unit,p.inside]
  let q : Motion := ⟨a,conj (p.turn a),ha,by rw [Complex.norm_conj,p.turn_unit ha]⟩
  have z : (p.comp q).origin = 0 := by
    change p.atZ a = 0
    rw [Motion.atZ,show p.phase * a = -p.origin by
      unfold a; rw [mul_neg,←mul_assoc,p.unit_prod,one_mul],
      add_neg_cancel,zero_div]
  have t : (p.comp q).phase = 1 := by
    change p.turn a * conj (p.turn a) = 1
    rw [Motion.mulbar,p.turn_unit ha]
    norm_num
  refine ⟨q,fun w hw => ?_⟩
  rw [←p.comp_apply q hw,Motion.atZ,z,t]
  simp

private theorem twice (e : Bool) (v : ℂ) : direct e (direct e v) = v := by
  cases e <;> simp [direct_value]

section
variable (e : Bool) (q : Motion) (w : ℂ) (hw : ‖w‖ < 1)

include hw in
private theorem regular : ContDiffAt ℝ 2 (fun u => direct e (q.atZ u)) w := by
  have d : ContDiffAt ℂ 2 q.atZ w := by
    unfold Motion.atZ
    refine ContDiffAt.div ?_ ?_ (q.den_ne hw)
    · exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id))
  exact (direct e).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp w
    (d.restrict_scalars ℝ)

private def slope := q.phase * (1-(‖q.origin‖^2:ℝ)) / q.den w ^ 2

private theorem slope_norm : ‖slope q w‖ = q.scaleAt w := by
  rw [slope,Motion.scaleAt,norm_div,norm_mul,norm_pow,q.unit,one_mul,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos q.gap]

include hw

private theorem derivative (v : ℂ) :
    fderiv ℝ (fun u => direct e (q.atZ u)) w v = direct e (v * slope q w) := by
  have d := (direct e).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp w
    ((q.jac hw).hasFDerivAt.restrictScalars ℝ)
  exact DFunLike.congr_fun d.fderiv v

private theorem oriented (v : ℂ) :
    fderiv ℝ (fun u => direct e (q.atZ u)) w (Complex.I * v) =
    (if e then 1 else -1 : ℝ) •
      (Complex.I * fderiv ℝ (fun u => direct e (q.atZ u)) w v) := by
  rw [derivative e q w hw,derivative e q w hw,mul_assoc,direct_mul]
  cases e <;> simp [direct_value]

private theorem scaled (v : ℂ) :
    ‖fderiv ℝ (fun u => direct e (q.atZ u)) w v‖ * factor w =
      factor (direct e (q.atZ w)) * ‖v‖ := by
  rw [derivative e q w hw,direct_norm,norm_mul,slope_norm,factor,factor,direct_norm,
    q.boundaryScale hw]
  ring
end

theorem prescribed (z : ℂ) (h : ‖z‖ < 1) (i : Face) (v : ℂ) (hv : v ∈ Hurwitz.sector)
    (d : Motion) (hd : d ∈ gamma) (hdz : d.atZ z = place i v) :
    ∃ t : Transfer z, t.i = i ∧ t.ε = (if (item i).sign then (1:ℝ) else -1) ∧
      ∀ w, ‖w‖ < 1 → ∀ u, ‖u‖ < 1 → d.atZ w = place i u → t.T w = u := by
  let e := (item i).sign
  let p := (lifts i).comp (Layout.turned Hurwitz.shift e)
  obtain ⟨a,ha⟩ := right_inverse p
  let q := a.comp d
  have ueq (w : ℂ) (hw : ‖w‖ < 1) : p.atZ (q.atZ w) = d.atZ w := by
    unfold q
    rw [a.comp_apply _ hw,ha _ (d.maps hw)]
  have eq (w : ℂ) (hw : ‖w‖ < 1) : place i (direct e (q.atZ w)) = d.atZ w := by
    have m : ‖direct e (q.atZ w)‖ < 1 := by rw [direct_norm]; exact q.maps hw
    rw [as_motion _ m]
    change p.atZ (direct e (direct e (q.atZ w))) = _
    rw [twice,ueq _ hw]
  have pull (w : ℂ) (hw : ‖w‖ < 1) (u : ℂ) (hu : ‖u‖ < 1) (ed : d.atZ w = place i u) :
      direct e (q.atZ w) = u := by
    have t : q.atZ w = direct e u := by
      apply p.injective_at (q.maps hw) (by rw [direct_norm]; exact hu)
      rw [ueq _ hw,ed,as_motion i hu]
    rw [t,twice]
  refine ⟨⟨i,fun u => direct e (q.atZ u),if e then 1 else -1,?_,?_,?_,
    fun w hw => ⟨d,hd,(eq w hw).symm⟩,regular e q,oriented e q,scaled e q⟩,rfl,rfl,pull⟩
  · cases e <;> simp
  · change direct e (q.atZ z) ∈ Hurwitz.sector
    rw [pull z h v hv.1 hdz]
    exact hv
  · intro w hw
    rw [direct_norm]
    exact q.maps hw

theorem transfer (z : ℂ) (h : ‖z‖ < 1) : Nonempty (Transfer z) := by
  obtain ⟨u,hu,i,r⟩ := place_cover h
  obtain ⟨d,hd,ed⟩ := orbit_symm (place_in i hu.1) r
  obtain ⟨t,_⟩ := prescribed z h i u hu d hd ed
  exact ⟨t⟩

#print axioms prescribed
#print axioms transfer
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
