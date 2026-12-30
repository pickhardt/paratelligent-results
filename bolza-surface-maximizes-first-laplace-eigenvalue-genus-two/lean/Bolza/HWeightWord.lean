import HWeightOps
import HSixMirror
import WAreaOrient

/-! Transport of weight-two fields. For an orthogonal tangent map A,
the induced action sends v to A(1) A(v), in either orientation. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Moment Weight Filter Metric Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

def revWord : Word → Bool
  | [] => false
  | i::w => if i = 1 then revWord w else !(revWord w)

def turnWord : Word → X → ℂ ≃ₗᵢ[ℝ] ℂ
  | [], _ => LinearIsometryEquiv.refl ℝ ℂ
  | i::w, x => (turnWord w x).trans (q.mirrorGerm.A i (q.mirrors.act w x))

theorem turn_action (w : Word) (x : X) (z : ℂ) (hz : ‖z‖ < 1) :
    q.mirrors.act w (p x z) = p (q.mirrors.act w x) (q.turnWord w x z) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Frame.act,ih,q.mirror_action i _ _ (by rwa [LinearIsometryEquiv.norm_map])]
    rfl

theorem turn_orient (w : Word) (x : X) (z : ℂ) :
    q.turnWord w x z = q.turnWord w x 1 * orientDisk (revWord w) z := by
  induction w with
  | nil => exact (one_mul z).symm
  | cons i w ih =>
    rw [turnWord,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
        q.mirrorGerm.orient i _ (q.turnWord w x z),q.mirrorGerm.orient i _ (q.turnWord w x 1),ih]
    by_cases h : i = 1 <;> cases e : revWord w <;>
      simp [revWord,h,e,orientDisk,star_mul',mul_assoc]

theorem turn_unique {u v : Word} (e : ∀ y, q.mirrors.act u y = q.mirrors.act v y) (x : X) :
    q.turnWord u x = q.turnWord v x := by
  let A := (q.turnWord u x).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (q.turnWord v x).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨s,hs,h⟩ := centered.move.locally_injective centered.op (q.mirrors.act v x)
    0 (mem_ball_self one_pos)
  have eq : A =ᶠ[𝓝 (0:ℂ)] B := by
    have a : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
    have b : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
    filter_upwards [a hs,b hs,ball_mem_nhds (0:ℂ) one_pos] with z za zb hz
    rw [mem_ball,dist_zero_right] at hz
    apply h za zb
    exact (congrArg (fun y => p y (q.turnWord u x z)) (e x).symm).trans
      ((q.turn_action u x z hz).symm.trans ((e _).trans (q.turn_action v x z hz)))
  have l := eq.fderiv_eq (𝕜:=ℝ)
  rw [A.fderiv,B.fderiv] at l
  apply LinearIsometryEquiv.ext
  exact fun z => DFunLike.congr_fun l z

def doubleTurn (w : Word) (x : X) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  (q.turnWord w x).trans (rotate (q.turnWord w x 1) (by rw [LinearIsometryEquiv.norm_map,norm_one]))

theorem double_apply (w : Word) (x : X) (z : ℂ) :
    q.doubleTurn w x z = q.turnWord w x 1 ^ 2 * orientDisk (revWord w) z := by
  change q.turnWord w x 1 * q.turnWord w x z = _
  rw [q.turn_orient w x z,pow_two,mul_assoc]

def moveRows (w : Word) (x : X) (v : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  q.doubleTurn w x (Rows.run w v j)

theorem move_nil (x : X) (v : Fin 3 → ℂ) : q.moveRows [] x v = v := by
  funext j
  exact one_mul _

theorem move_cons (i : Fin 3) (w : Word) (x : X) (v : Fin 3 → ℂ) (j : Fin 3) :
    q.moveRows (i::w) x v j = q.mirrorGerm.A i (q.mirrors.act w x) 1 ^ 2 *
      (if i = 1 then State.odd i (q.moveRows w x v) j
       else star (State.odd i (q.moveRows w x v) j)) := by
  have L : State.odd i (q.moveRows w x v) j =
      q.doubleTurn w x (State.odd i (Rows.run w v) j) := by
    obtain ⟨m,h|h⟩ := Rows.step_row i j <;> rw [h,h] <;> simp only [map_neg,moveRows]
  rw [L]
  let A := q.mirrorGerm.A i (q.mirrors.act w x)
  let B := q.turnWord w x
  let u := State.odd i (Rows.run w v) j
  change A (B 1) * A (B u) = A 1 ^ 2 * (if i = 1 then B 1 * B u else star (B 1 * B u))
  have a (t : ℂ) : A t = A 1 * (if i = 1 then t else star t) := q.mirrorGerm.orient _ _ _
  rw [a (B 1),a (B u)]
  by_cases h : i = 1 <;> simp only [h,if_true,if_false,star_mul'] <;> ring

theorem move_append (w v : Word) (x : X) (a : Fin 3 → ℂ) :
    q.moveRows (w ++ v) x a = q.moveRows w (q.mirrors.act v x) (q.moveRows v x a) := by
  induction w with
  | nil => rw [List.nil_append,q.move_nil]
  | cons i w ih =>
    funext j
    rw [List.cons_append,q.move_cons,q.move_cons,ih,Frame.act_append]

theorem move_one (i : Fin 3) (x : X) (v : Fin 3 → ℂ) (j : Fin 3) :
    q.moveRows [i] x v j = q.mirrorGerm.A i x 1 ^ 2 *
      (if i = 1 then State.odd i v j else star (State.odd i v j)) := by
  rw [q.move_cons,q.move_nil]
  rfl

#print axioms turn_unique
#print axioms move_cons
#print axioms move_append
end
end Bolza.Quasi.Surface.Layout
