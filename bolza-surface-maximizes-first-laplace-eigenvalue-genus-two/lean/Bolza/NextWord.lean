import TwentyMatch

/-! # Disk coordinates and component axes for arbitrary mirror words

A normal form records a disk and an element of its stabilizer. The same
reduction acts on the component vectors. Thus the coordinate calculated
in the original word can be used with the transported row of coefficients,
even when several different words name the same disk.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

def label (g : Word) := (Flag.split (Flag.normal g)).1
def place (g : Word) (z : ℂ) := diskSpin (Flag.split (Flag.normal g)).2 z

theorem place_norm (g : Word) (z : ℂ) : ‖place g z‖ = ‖z‖ := norm_diskSpin _ z

omit [T2Space X] in
theorem word_disk (g : Word) (z : ℂ) (hz : ‖z‖ < 1) :
    q.mirrors.act g (p q.center z) = q.disk (label g) (place g z) := by
  have a := q.lift.relations (onto_center centered q.center)
  rw [Frame.reduce a, Flag.word, Flag.form, Frame.act_append,
    tail_diskSpin (f:=q.mirrors) q.lift _ hz]
  rfl

omit [T2Space X] in
theorem location (g : Word) (z : ℂ) (hz : ‖z‖^2 ≤ 0.41) :
    q.point (label g) (q.mirrors.act g (p q.center z)) = place g z := by
  rw [q.word_disk g z (by nlinarith), point]
  apply Window.recover _ (q.disk_inj _)
  rwa [place_norm]

variable {d : ℕ} {t : Family}

theorem transform_normal (M : Mat d) (a : Relations (M 0) (M 1) (M 2))
    (g : Word) (v : Fin d → ℝ) :
    transform M g v = transform M (Flag.word (Flag.normal g)) v := by
  rw [transform_run,transform_run]
  exact Flag.reduce (g:=M) a g v

def wordAxes (o : ChannelOrder t d) (M : Mat d) (h : Orth M)
    (g : Word) (i : Fin d) : Axes where
  c := o.row M g i
  bound r := by
    unfold ChannelOrder.row
    split
    · exact transform_entry h _ _ _
    · norm_num

theorem wordAxes_raw (o : ChannelOrder t d) (M : Mat d) (h : Orth M)
    (l : LinearAction M) (g : Word) (i : Fin d) (z : ℂ) :
    (wordAxes o M h g i).raw t z = transform M g (o.base z) i := by
  rw [Axes.raw,← o.rows,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,wordAxes,ChannelOrder.row_code]
  exact transform_expand l g (o.base z) i

def rowT (g : Word) (i : Fin 3) : Axes := wordAxes orderT T orthT g i

theorem rowT_raw (g : Word) (i : Fin 3) (z : ℂ) :
    (rowT g i).raw .T z = transform T g (bareT z) i :=
  wordAxes_raw orderT T orthT linearT g i z

theorem placeT (g : Word) (z : ℂ) (i : Fin 3) :
    (axesT i (label g)).raw .T (place g z) = transform T g (bareT z) i := by
  rw [transform_normal T relT g]
  exact axesT_word i (Flag.normal g) z

def rowU (g : Word) (i : Fin 4) : Axes := wordAxes orderU U orthU g i

theorem rowU_raw (g : Word) (i : Fin 4) (z : ℂ) :
    (rowU g i).raw .U z = transform U g (bareU z) i :=
  wordAxes_raw orderU U orthU linearU g i z

theorem placeU (g : Word) (z : ℂ) (i : Fin 4) :
    (axesU i (label g)).raw .U (place g z) = transform U g (bareU z) i := by
  rw [transform_normal U relU g]
  exact axesU_word i (Flag.normal g) z

def rowE (g : Word) (i : Fin 2) : Axes := wordAxes orderE E orthE g i

theorem rowE_raw (g : Word) (i : Fin 2) (z : ℂ) :
    (rowE g i).raw .E z = transform E g (bareE z) i :=
  wordAxes_raw orderE E orthE linearE g i z

theorem placeE (g : Word) (z : ℂ) (i : Fin 2) :
    (axesE i (label g)).raw .E (place g z) = transform E g (bareE z) i := by
  rw [transform_normal E relE g]
  exact axesE_word i (Flag.normal g) z

#print axioms place_norm
#print axioms word_disk
#print axioms location
#print axioms transform_normal
#print axioms wordAxes_raw
#print axioms rowT_raw
#print axioms rowU_raw
#print axioms rowE_raw
#print axioms placeT
#print axioms placeU
#print axioms placeE
end
end Bolza.Quasi.Surface.Layout
