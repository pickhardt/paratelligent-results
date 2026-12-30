import QExpand
import QSRecover

/-! The three side maps generate transport of the canonical coordinates.
Composition keeps track of the conjugation on the reversing coset. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset Symmetry.Canonical ComplexColumn
open Symmetry.Projective (enumeration item_inj named)
open Symmetry.Fano (E0 reflection_induction)
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

structure WallAction (a : Triangulation H μ ν g) (v : S → Triple) where
  side : Tiles.Atlas.Wall → M
  change : ∀ (w : Tiles.Atlas.Wall) k, item k = Column.side w → ∀ x,
    v (a.move slides k x) = paint (side w) (orientTriple (item k).sign (v x))

namespace WallAction
variable {a : Triangulation H μ ν g} {v : S → Triple} (r : WallAction a v)

def combine (A B : M) (e : Bool) : M := mult A (fun i j => direct e (B i j))

theorem compose (A B : M) (e f : Bool) (p : Triple) :
    paint A (orientTriple e (paint B (orientTriple f p))) =
      paint (combine A B e) (orientTriple (if e then f else !f) p) := by
  funext i
  cases e <;> cases f <;>
    simp [paint,combine,orientTriple,direct_value,mult,Fin.sum_univ_three] <;> ring

include r in
theorem complete (u : Column.G) (hu : u ∈ Column.group) :
    ∃ A : M, ∀ k, item k = u → ∀ x,
      v (a.move slides k x) = paint A (orientTriple (item k).sign (v x)) := by
  refine reflection_induction (fun g => ∃ A : M, ∀ k, item k = g → ∀ x,
    v (a.move slides k x) = paint A (orientTriple (item k).sign (v x))) ?_ ?_ u hu
  · refine ⟨one,?_⟩
    intro k hk x
    have p : item 0 = E0 := by rw [enumeration]; rfl
    have b := item_inj (hk.trans p.symm)
    subst k
    rw [a.move_one,p]
    funext i
    simp [paint,one,orientTriple,direct_value,show E0.sign = true by decide]
  · rintro w y hy ⟨B,hB⟩
    obtain ⟨i,hi⟩ := labelled_element (Tiles.Atlas.wall w)
    obtain ⟨j,hj⟩ := labelled_element hy
    refine ⟨combine (r.side w) B (item i).sign,?_⟩
    intro k hk x
    have e : (item i).times (item j) = item k := by rw [hi,hj,hk]
    rw [a.move_times i j k e,r.change w i hi,hB j hj,compose,← e,times_sign]

def matrix (u : Column.G) : M :=
  if h : u ∈ Column.group then (r.complete u h).choose else one

theorem all (k : Symmetry.G) (x : S) :
    v (a.move slides k x) = paint (r.matrix (item k)) (orientTriple (item k).sign (v x)) := by
  rw [matrix,dif_pos (named k)]
  exact (r.complete _ (named k)).choose_spec k rfl x

theorem positive (k : Symmetry.G) (s : (item k).sign = true) (x : S) :
    v (a.move slides k x) = paint (r.matrix (item k)) (v x) := by
  rw [r.all,s]
  rfl

def rotation (h : Covers v)
    (hd : ∃ k : Symmetry.G, (item k).sign = true ∧
      ∃ z : ℂ, z^7 = 1 ∧ z ≠ 1 ∧ ∀ x, v (a.move slides k x) = paint (seventh z) (v x))
    (hc : ∃ k : Symmetry.G, (item k).sign = true ∧
      ∀ x, v (a.move slides k x) = paint cycle (v x)) : Rotation a v where
  A := r.matrix
  change := r.positive
  diagonal := by
    obtain ⟨k,s,z,t,n,e⟩ := hd
    exact ⟨item k,named k,s,z,t,n,Rotation.agree h (fun x => (r.positive k s x).symm.trans (e x))⟩
  cyclic := by
    obtain ⟨k,s,e⟩ := hc
    exact ⟨item k,named k,s,Rotation.agree h (fun x => (r.positive k s x).symm.trans (e x))⟩

#print axioms all
#print axioms rotation
end WallAction
end
end Klein.Stability.Tiles.Triangulation
