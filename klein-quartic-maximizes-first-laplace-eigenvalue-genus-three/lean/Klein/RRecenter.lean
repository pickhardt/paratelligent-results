import RSurject

/-! Recenter a disk at a chosen representative of a point of the quotient.
The change of frame is determined up to the choice of deck motion. Choose
on the base chamber and transport to keep the turn equivariant. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

structure Selection (r : Layout a) where
  atlas : DiskAtlas μ
  found : ∀ x z, ‖z‖ < 1 → SamePoint (r.point (atlas.pt x z)) (r.image x z)

namespace Selection
variable {r : Layout a} (s : Selection r)

def natural := a.liftedAtlas s.atlas r.motion

theorem natural_move (k : Symmetry.G) (x : S) (z : ℂ) :
    s.natural.pt (a.move slides k x) z = a.move slides k (s.natural.pt x z) :=
  a.lifted_move s.atlas r.motion k x z

theorem locate (x : S) {z : ℂ} (hz : ‖z‖ < 1) :
    SamePoint (r.point (s.natural.pt x z)) (r.image x z) := by
  have e := r.translate (a.label x) (z:=0) (w:=z) (by simp) hz (s.found (a.basePoint x) z hz)
  rw [a.rebuild] at e
  exact e

def Align (x : S) (z τ : ℂ) := ∀ t : ℝ, ‖(t:ℂ)‖ < 1 →
    SamePoint (r.image (s.natural.pt x z) t) (r.image x (diskChange z τ t))

theorem turn_exists (x : S) (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ s.Align x z τ := by
  let y := s.natural.pt x z
  obtain ⟨δ,hδ,hd⟩ := (r.cover.fibers _ _ (r.center_in y) (r.site_in x hz)).mp (s.locate x hz)
  have eq : δ.atZ (r.frame y).origin = (r.frame x).atZ (direct (a.light x) z) := by
    rw [r.frame_origin,r.frame_site x hz]
    exact hd
  obtain ⟨τ,u,e⟩ := Motion.shift (r.frame x) δ (r.frame y) (a.light x) z hz eq
  refine ⟨τ,u,fun t ht => ?_⟩
  apply (r.cover.fibers _ _ (r.site_in y ht) (r.site_in x (disk_inside hz u ht))).mpr
  refine ⟨δ,hδ,?_⟩
  rw [←r.frame_site y ht,←r.frame_site x (disk_inside hz u ht),
    show direct (a.light y) (t:ℂ) = (t:ℂ) by cases a.light y <;> simp [direct_value]]
  exact e t ht

def seed (x : S) (z : ℂ) : ℂ :=
  if h : z ≠ 0 ∧ ‖z‖ < 1 then (s.turn_exists x z h.2).choose else 1

theorem seed_good (x : S) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖s.seed x z‖ = 1 ∧ s.Align x z (s.seed x z) := by
  by_cases h : z = 0
  · subst z
    rw [show s.seed x 0 = 1 by simp [seed]]
    refine ⟨norm_one,fun t _ => ?_⟩
    rw [s.natural.center,show diskChange 0 1 t = (t:ℂ) by simp [diskChange]]
    exact SamePoint.refl _
  · rw [seed,dif_pos (And.intro h hz)]
    exact (s.turn_exists x z hz).choose_spec

def turn (x : S) (z : ℂ) := s.seed (a.basePoint x) z

theorem turn_move (k : Symmetry.G) (x : S) (z : ℂ) :
    s.turn (a.move slides k x) z = s.turn x z := by rw [turn,a.base_move,turn]

theorem turn_good (x : S) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖s.turn x z‖ = 1 ∧ s.Align x z (s.turn x z) := by
  obtain ⟨u,h⟩ := s.seed_good (a.basePoint x) hz
  refine ⟨u,fun t ht => ?_⟩
  have e := r.translate (a.label x) ht (disk_inside hz u ht) (h t ht)
  rw [←s.natural_move,a.rebuild] at e
  exact e

def disks : Trivialization μ where
  toDiskAtlas := s.natural
  orientation := a.light
  phase x z := s.turn x z ^ 2
  identity x := by simp [turn,seed]
  unit x z hz := by rw [norm_pow,(s.turn_good x hz).1,one_pow]

#print axioms turn_good
#print axioms disks
end Selection
end
end Klein.Stability.Tiles.Triangulation
