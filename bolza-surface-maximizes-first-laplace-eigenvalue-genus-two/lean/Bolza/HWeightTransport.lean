import HWeightWord
import HWeightPhase
import HSixPhase
import HScalarField
import TwentySix

/-! The same expression gives a polynomial row in each of the six
base disks and the raw trial weight on each of the 96 tiles. -/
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

theorem move_eq {u v : Word} (e : ∀ y, q.mirrors.act u y = q.mirrors.act v y)
    (x : X) (a : Fin 3 → ℂ) : q.moveRows u x a = q.moveRows v x a := by
  have h : Rows.run u a = Rows.run v a := by
    unfold Rows.run
    rw [Flag.reduce (g:=State.odd) Rows.odd_rel u,Flag.reduce (g:=State.odd) Rows.odd_rel v,
      q.words_normal e]
  funext j
  change q.turnWord u x 1 * q.turnWord u x (Rows.run u a j) =
    q.turnWord v x 1 * q.turnWord v x (Rows.run v a j)
  rw [q.turn_unique e,h]

def seed (z : ℂ) (i : Fin 3) := phase centered q.center z ^ 2 * Rows.raw z i

def weightAt (w : Word) (z : ℂ) := q.moveRows w (p q.center z) (q.seed z)

omit [T2Space X] [BorelSpace X] [CompactSpace X] in
theorem seed_odd (z : ℂ) (i j : Fin 3) :
    State.odd i (q.seed z) j = phase centered q.center z ^ 2 * State.odd i (Rows.raw z) j := by
  obtain ⟨m,h|h⟩ := Rows.step_row i j <;> rw [h,h] <;> simp only [seed,mul_neg]

omit [T2Space X] in
theorem weight_flip (z : ℂ) (hz : ‖z‖ < 1) : q.weightAt [0] z = q.seed (star z) := by
  have e := q.phase_flip z hz
  rw [q.mirrorGerm.orient,if_neg (by decide : (0:Fin 3) ≠ 1)] at e
  funext j
  rw [weightAt,q.move_one,if_neg (by decide : (0:Fin 3) ≠ 1),q.seed_odd,seed,
      Rows.raw_star,← e,star_mul',star_pow,mul_pow,mul_assoc]

omit [T2Space X] in
theorem weight_turn (z : ℂ) (hz : ‖z‖ < 1) : q.weightAt [1] z = q.seed (spin z) := by
  have e := q.phase_turn z hz
  rw [q.mirrorGerm.orient,if_pos rfl] at e
  funext j
  rw [weightAt,q.move_one,if_pos rfl,q.seed_odd,seed,Rows.raw_spin,← mul_assoc,← mul_pow,
      e,mul_pow,mul_assoc]

omit [T2Space X] in
theorem weight_join (u v : Word) (z y : ℂ) (e : q.mirrors.act v (p q.center z) = p q.center y)
    (a : q.weightAt v z = q.seed y) : q.weightAt (u ++ v) z = q.weightAt u y := by
  unfold weightAt at *
  rw [q.move_append,e,a]

omit [T2Space X] in
theorem weight_tail (k : Fin 16) (z : ℂ) (hz : ‖z‖ < 1) :
    q.weightAt (Flag.tail k) z = q.seed (diskSpin k z) := by
  have rep (n : ℕ) (t : ℂ) (h : ‖t‖ < 1) :
      q.mirrors.act (List.replicate n 1) (p q.center t) = p q.center (spin^[n] t) ∧
      q.weightAt (List.replicate n 1) t = q.seed (spin^[n] t) := by
    induction n with
    | zero => exact ⟨rfl,q.move_nil _ _⟩
    | succ n ih =>
      have l : ‖spin^[n] t‖ < 1 := by rwa [norm_iterate_spin]
      rw [List.replicate_succ,Function.iterate_succ_apply']
      exact ⟨by rw [Frame.act,ih.1,q.lift.rot _ l],
        (q.weight_join [1] _ _ _ ih.1 ih.2).trans (q.weight_turn _ l)⟩
  rw [Flag.tail,diskSpin]
  split
  · rw [List.append_nil]
    exact (rep _ _ hz).2
  · rw [q.weight_join _ [0] z (star z) (q.lift.flip z hz) (q.weight_flip z hz)]
    exact (rep _ _ (star_inside hz)).2

omit [T2Space X] in
theorem weight_split (k : Fin 96) (z : ℂ) (hz : ‖z‖ < 1) :
    q.weightAt (Flag.word k) z =
      q.weightAt (Flag.head (Flag.split k).1) (diskSpin (Flag.split k).2 z) :=
  q.weight_join _ _ _ _ (tail_diskSpin (f:=q.mirrors) q.lift _ hz) (q.weight_tail _ z hz)

#print axioms move_eq
#print axioms weight_split
end
end Bolza.Quasi.Surface.Layout
