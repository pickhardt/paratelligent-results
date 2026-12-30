import HWeightAcross

/-! Oriented coordinate charts for the six polynomial rows. A reversing
representative uses the conjugate disk parameter. Its action on the
coefficient is then absorbed by a fixed row and sign. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Moment Weight Filter Metric Topology Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

def diskUnit (w : Word) (z : ℂ) :=
  let t := orientDisk (revWord w) z
  q.turnWord w (p q.center t) (phase centered q.center t)

theorem disk_unit (w : Word) (z : ℂ) : ‖q.diskUnit w z‖ = 1 := by
  simp only [diskUnit,LinearIsometryEquiv.norm_map,Rows.phase_unit]

theorem positioned_action (w : Word) (z b : ℂ) :
    q.turnWord w (p q.center (orientDisk (revWord w) b))
      (Poincare.Center.transition centered q.center (orientDisk (revWord w) b)
        (orientDisk (revWord w) z)) = Tube.shift b (q.diskUnit w b) z := by
  unfold Poincare.Center.transition diskUnit
  conv_lhs => rw [q.turn_orient]
  conv_rhs => rw [q.turn_orient]
  cases h : revWord w <;>
    simp [orientDisk,Tube.shift,Complex.star_def,mul_assoc]

def rowDisks : OrientedDisks p q.center q.mirrors where
  reverse i := revWord (Flag.head i)
  phase i := q.diskUnit (Flag.head i)
  law i b hb := by
    refine ⟨q.disk_unit _ _,?_⟩
    intro z hz
    let w := Flag.head i
    have small (u : ℂ) (hu : u ∈ ball (0:ℂ) 1) : orientDisk (revWord w) u ∈ ball (0:ℂ) 1 := by
      rwa [mem_ball,dist_zero_right,orientDisk_norm,← dist_zero_right,← mem_ball]
    have h := Tube.shift_ball (small b hb) (unit centered q.center (small b hb)) (small z hz)
    rw [mem_ball,dist_zero_right] at h
    have t := q.turn_action w (p q.center (orientDisk (revWord w) b)) _ h
    change q.mirrors.act w (p (p q.center (orientDisk (revWord w) b))
      (Poincare.Center.transition centered q.center _ _)) = _ at t
    have T := q.positioned_action w z b
    unfold Poincare.Center.transition at T
    rw [Poincare.Center.change centered q.center (small b hb) (small z hz),
        T] at t
    exact t.symm

theorem weight_disk (w : Word) (z : ℂ) (j : Fin 3) :
    q.weightAt w z j = q.diskUnit w (orientDisk (revWord w) z) ^ 2 *
      orientDisk (revWord w) (Rows.run w (Rows.raw z) j) := by
  have e : Rows.run w (q.seed z) = fun i =>
      phase centered q.center z ^ 2 * Rows.run w (Rows.raw z) i :=
    Rows.map_run w _ (fun u => phase centered q.center z ^ 2 * u) (fun _ => mul_neg _ _)
  unfold weightAt moveRows diskUnit
  rw [orient_twice,e,q.double_apply,q.turn_orient w _ (phase centered q.center z)]
  cases revWord w <;> simp only [orientDisk,if_true,Bool.false_eq_true,if_false,
    star_mul',star_pow,mul_pow,mul_assoc]

private theorem oriented_row (e : Bool) (m : Fin 3) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ z, orientDisk e (Rows.raw z m) = s * Rows.raw (orientDisk e z) m := by
  cases e with
  | false => exact ⟨1,norm_one,fun _ => (one_mul _).symm⟩
  | true =>
    fin_cases m
    · exact ⟨1,norm_one,fun z => by simp only [orientDisk,if_true,Rows.raw_star]; norm_num [State.odd,Rows.third]⟩
    · exact ⟨-1,by simp,fun z => by simp only [orientDisk,if_true,Rows.raw_star]; norm_num [State.odd,Rows.third]⟩
    · exact ⟨1,norm_one,fun z => by simp only [orientDisk,if_true,Rows.raw_star]; norm_num [State.odd,Rows.third]; rfl⟩

theorem row_factor (w : Word) (j : Fin 3) :
    ∃ (m : Fin 3) (s : ℂ), ‖s‖ = 1 ∧ ∀ z, q.weightAt w z j =
      s * (q.diskUnit w (orientDisk (revWord w) z) ^ 2 * Rows.raw (orientDisk (revWord w) z) m) := by
  obtain ⟨m,h⟩ := Rows.row w j
  obtain ⟨s,hs,c⟩ := oriented_row (revWord w) m
  rcases h with h|h
  · refine ⟨m,s,hs,fun z => ?_⟩
    rw [q.weight_disk,h,c]
    ring
  · refine ⟨m,-s,by rwa [norm_neg],fun z => ?_⟩
    have N (e : Bool) (u : ℂ) : orientDisk e (-u) = -orientDisk e u := by
      cases e <;> simp [orientDisk]
    rw [q.weight_disk,h,N,c]
    ring

theorem column_exists (j : Fin 3) : ∃ d : DiskColumn p q.center q.mirrors, ∀ i z,
    d.piece i z = q.weightAt (Flag.head i) z j := by
  choose m s u h using fun i => q.row_factor (Flag.head i) j
  exact ⟨⟨q.rowDisks,m,s,u⟩,fun i z => (h i z).symm⟩

def rowColumn (j : Fin 3) := (q.column_exists j).choose

theorem column_piece (j : Fin 3) : (q.rowColumn j).piece =
    fun i z => q.weightAt (Flag.head i) z j :=
  funext fun i => funext fun z => (q.column_exists j).choose_spec i z

theorem column_mirror [T2Space X] (j : Fin 3) : MirrorRows q.mirrors (q.rowColumn j).piece := by
  rw [q.column_piece]
  exact q.weight_mirror_rows j

#print axioms rowDisks
#print axioms column_piece
#print axioms column_mirror
end
end Bolza.Quasi.Surface.Layout
