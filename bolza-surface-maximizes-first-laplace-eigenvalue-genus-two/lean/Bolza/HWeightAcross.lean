import HWeightTransport
import WAreaSelection

/-! A single tangent and a single real isometry compare the two
quadratic rows at a circular mirror. The derivative of the reflected
unit vector contributes exactly the opposite frame rotation. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Moment Weight Filter Metric Topology Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirror

def evalFrame (z : ℂ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE.trans (rotate (phase centered q.center z ^ 2)
    (by rw [norm_pow,Rows.phase_unit,one_pow]))

omit [T2Space X] [BorelSpace X] [CompactSpace X] in
theorem eval_seed (z : ℂ) (j : Fin 3) :
    q.seed z j = q.evalFrame z (Weight.eval j.val z (axisScale z)) := by
  change _ = phase centered q.center z ^ 2 * star (Weight.eval j.val z (axisScale z))
  have hr : star (axisScale z) = axisScale z := Complex.conj_ofReal _
  rw [Weight.eval,star_mul',star_pow,hr]
  simp only [seed,Rows.raw,Cert.beltrami,axisScale,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

def acrossSeed (z : ℂ) (j : Fin 3) := q.evalFrame z (acrossValue j.val z (axisScale z))

omit [T2Space X] [BorelSpace X] [CompactSpace X] in
theorem across_odd (z : ℂ) (j : Fin 3) :
    State.odd 2 (q.acrossSeed z) j = phase centered q.center z ^ 2 *
      Weight.eval j.val (circle z) (fderiv ℝ circle z (axisScale z)) := by
  have aux (i : Fin 3) : q.acrossSeed z i =
      phase centered q.center z ^ 2 * star (acrossValue i.val z (axisScale z)) := rfl
  have h₀ : (2:Fin 3) ≠ 0 := by decide
  have h₁ : (2:Fin 3) ≠ 1 := by decide
  fin_cases j <;> norm_num [State.odd,h₀,h₁,aux,acrossValue,Rows.third]
  all_goals exact Or.inl rfl

private theorem across_cancel (a r s u t Q : ℂ) (hu : u ≠ 0)
    (h : a * star r = s * (t/u)) (ha : ‖a‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    a^2 * star (r^2 * (Q * t^2)) = s^2 * star (Q * u^2) := by
  let d := t/u
  have hd : ‖d‖ = 1 := by
    have e := congrArg norm h
    rw [norm_mul,norm_star,ha,hr,norm_mul,hs,one_mul,one_mul] at e
    exact e.symm
  have unit : d * star d = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hd]
    norm_num
  calc
    _ = (a * star r)^2 * star Q * star (t^2) := by rw [star_mul',star_mul',star_pow]; ring
    _ = (s*d)^2 * star Q * star ((d*u)^2) := by rw [h,show d*u = t from div_mul_cancel₀ _ hu]
    _ = (d * star d)^2 * (s^2 * star (Q*u^2)) := by
      simp only [star_mul',star_pow]
      ring
    _ = _ := by rw [unit,one_pow,one_mul]

omit [T2Space X] in
theorem weight_cross (z : ℂ) (hz : ‖z‖ < 1) :
    q.moveRows [2] (p q.center z) (q.acrossSeed z) = q.seed (circle z) := by
  have h := q.phase_cross z hz
  rw [q.mirrorGerm.orient,if_neg (by decide : (2:Fin 3) ≠ 1)] at h
  funext j
  rw [q.move_one,if_neg (by decide : (2:Fin 3) ≠ 1),q.across_odd,q.eval_seed]
  exact across_cancel _ _ _ _ _ (Mirror.Q.component (fun n => circle z ^ n) j.val)
    (axisScale_ne (circle_inside hz)) h
    (by rw [LinearIsometryEquiv.norm_map,norm_one]) (Rows.phase_unit _ _ _) (Rows.phase_unit _ _ _)

omit [T2Space X] in
theorem reverse_action (w : Word) : ∃ v : Word, ∀ x, q.mirrors.act v (q.mirrors.act w x) = x := by
  have rel := q.lift.relations (onto_center centered q.center)
  have undo (i : Fin 3) : ∃ u : Word, ∀ y, q.mirrors.act u (q.mirrors.g i y) = y := by
    fin_cases i
    · exact ⟨[0],rel.ff⟩
    · exact ⟨[1,1,1,1,1,1,1],rel.rr⟩
    · exact ⟨[2],rel.cc⟩
  induction w with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨u,hu⟩ := undo i
    obtain ⟨v,hv⟩ := ih
    exact ⟨v ++ u,fun x => by rw [Frame.act_append,Frame.act,hu,hv]⟩

theorem lens_transport (i j : Fin 6) (k l : Fin 16) (z w : ℂ)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (cross : circle (diskSpin k z) = diskSpin l w)
    (e : ∀ x y, q.mirrors.act (Flag.head i) x = q.mirrors.act (Flag.head j) y →
      q.mirrors.g 2 (q.mirrors.act (Flag.tail k) x) = q.mirrors.act (Flag.tail l) y) :
    ∃ u : Word, q.weightAt (Flag.head i) z =
        q.moveRows u (p q.center (diskSpin k z)) (q.seed (diskSpin k z)) ∧
      q.weightAt (Flag.head j) w =
        q.moveRows u (p q.center (diskSpin k z)) (q.acrossSeed (diskSpin k z)) := by
  obtain ⟨r,hr⟩ := q.reverse_action (Flag.tail l)
  let v := Flag.head j ++ r
  have sur (a : Word) : Function.Surjective (q.mirrors.act a) := by
    induction a with
    | nil => exact Function.surjective_id
    | cons b a ih => exact (q.mirrors.g b).surjective.comp ih
  have left (x : X) : q.mirrors.act (Flag.head i) x =
      q.mirrors.act ((v ++ [2]) ++ Flag.tail k) x := by
    obtain ⟨y,hy⟩ := sur (Flag.head j) (q.mirrors.act (Flag.head i) x)
    rw [Frame.act_append,Frame.act_append]
    change _ = q.mirrors.act v (q.mirrors.g 2 (q.mirrors.act (Flag.tail k) x))
    rw [e _ _ hy.symm,show v = Flag.head j ++ r from rfl,Frame.act_append,hr,hy]
  have right (x : X) : q.mirrors.act (Flag.head j) x =
      q.mirrors.act (v ++ Flag.tail l) x := by
    rw [Frame.act_append,show v = Flag.head j ++ r from rfl,Frame.act_append,hr]
  have h : ‖diskSpin k z‖ < 1 := by rwa [norm_diskSpin]
  refine ⟨v ++ [2],(q.move_eq left _ _).trans
    (q.weight_join _ _ _ _ (tail_diskSpin (f:=q.mirrors) q.lift k hz) (q.weight_tail k z hz)),?_⟩
  refine (q.move_eq right _ _).trans ((q.weight_join _ _ _ _
      (tail_diskSpin (f:=q.mirrors) q.lift l hw) (q.weight_tail l w hw)).trans ?_)
  rw [q.move_append,q.weight_cross _ h,← cross]
  have a : q.mirrors.act [2] (p q.center (diskSpin k z)) =
      p q.center (circle (diskSpin k z)) := q.lift.cross _ h
  rw [a]
  rfl

theorem weight_mirror_rows (n : Fin 3) :
    MirrorRows q.mirrors (fun i z => q.weightAt (Flag.head i) z n) := by
  intro i j k l z w _ hz hw cross e
  have a : ‖z‖ < 1 := by nlinarith only [hz]
  have b : ‖w‖ < 1 := by nlinarith only [hw]
  obtain ⟨u,left,right⟩ := q.lens_transport i j k l z w a b cross e
  let t := diskSpin k z
  have h : ‖t‖ < 1 := by rwa [show t = diskSpin k z from rfl,norm_diskSpin]
  have ht : Tangent t (axisScale t) := by
    unfold Tangent axisScale
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) h.le)) (by norm_num))]
    linarith
  let A := q.doubleTurn u (p q.center t)
  obtain ⟨m,H⟩ := Rows.row u n
  have frame : ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ v : Fin 3 → ℂ,
      q.moveRows u (p q.center t) v n = R (v m) := by
    rcases H with H|H
    · exact ⟨A,fun v => congrArg A (H v)⟩
    · exact ⟨(LinearIsometryEquiv.neg ℝ).trans A,fun v => congrArg A (H v)⟩
  obtain ⟨R,F⟩ := frame
  refine ⟨m,axisScale t,(q.evalFrame t).trans R,ht,?_,?_⟩
  · exact (congrFun left n).trans ((F _).trans (congrArg R (q.eval_seed t m)))
  · exact (congrFun right n).trans (F _)

#print axioms weight_cross
#print axioms lens_transport
#print axioms weight_mirror_rows
end
end Bolza.Quasi.Surface.Layout
