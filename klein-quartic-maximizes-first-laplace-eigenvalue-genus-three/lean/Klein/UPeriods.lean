import UTransitions
import UMapping

/-! The period condition is equivalent to a finite family of functional
identities, indexed by a face and one of its three sides. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz
namespace DeckFrame
variable {Y : Type}

theorem periodic {D : Symmetry.G → ℂ → Y} (h : Transitions D) {x y : ℂ}
    (hx : ‖x‖ < 1) (e : Related gamma x y) : D 0 x = D 0 y := by
  obtain ⟨f,⟨q,r⟩,rfl⟩ := e
  let p : DeckFrame := ⟨q.principal,r.1,true⟩
  have s : (id.mul p).Named 0 := by
    rw [Named,mul_reduced,show p.reduced = Mat.id from q.reduce_principal,Mat.mul_id]
    exact id_named
  have g := transport D h p id 0 0 id_named s x hx
  rw [←q.principal.eval r]
  exact g.symm

def charts (F : ℂ → Y) (i : Symmetry.G) (z : ℂ) := F (conj ((frame i).atZ z))

theorem of_transitions (F : ℂ → Y) {D : Symmetry.G → ℂ → Y}
    (base : ∀ x, ‖x‖ < 1 → D 0 x = F (conj x)) (h : Transitions D)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (e : Related gamma x y) : F x = F y := by
  have n : ‖conj x‖ < 1 := by simpa using hx
  have m : ‖conj y‖ < 1 := by simpa using hy
  simpa only [base _ n,base _ m,starRingEnd_self_apply] using periodic h n (orbit_conj hx e)

theorem finite_periods (F : ℂ → Y) : Transitions (charts F) ↔
    ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → Related gamma x y → F x = F y := by
  constructor
  · exact of_transitions F (D:=charts F) (by simp [charts,frame_zero,id_apply])
  · intro h i n z hz
    have k := equivalent _ _ (right_wall _ (frame_named i) n) (frame_named _) hz
    rw [compose _ _ hz] at k
    have s := (frame i).maps ((wall n).maps hz)
    exact h _ _ (by simpa using s) (by simpa using (frame (Atlas.reflect false n i)).maps hz)
      (orbit_conj s k)

def word : List (Fin 3) → ℂ → ℂ
  | [], z => z
  | n::ns, z => (wall n).atZ (word ns z)

theorem involution (n : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) :
    (wall n).atZ ((wall n).atZ z) = z := by
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
  · have e : w0.inv = w0 := by
      unfold inv w0 twist
      simp only [Bool.false_eq_true,if_false]
      congr 1
      simp [Hurwitz.flip,Hurwitz.adj,j0]
    simpa only [e] using w0.reverse hz
  · simp [wall,wall1]
  · simp [wall,wall2]

theorem generated (p : DeckFrame) :
    ∃ ns, ∀ z : ℂ, ‖z‖ < 1 → p.atZ z = word ns z := by
  let P := fun r : DeckFrame => ∃ ns, ∀ z : ℂ, ‖z‖ < 1 → r.atZ z = word ns z
  have b : ∀ n : Fin 3, ∀ r, P ((wall n).mul r) → P r := by
    rintro n r ⟨ns,h⟩
    refine ⟨n::ns,fun z hz => ?_⟩
    rw [word,←h z hz,compose _ _ hz,involution _ (r.maps hz)]
  refine descent P ?_ b p
  intro q m
  rw [show q.atZ 0 = q.q.act 0 by simp [atZ,turn]] at m
  obtain ⟨c,d,ab⟩ := q.q.origin_kind q.unit m
  exact axes P (fun r a f g l => ⟨[],fun z _ => (r.scalar a f g l).1 z⟩) b q c d ab

#print axioms generated
#print axioms finite_periods
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
