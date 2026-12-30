import NextOctagon
import NextUndo

/-! # Fibers as orbits of finite words

The closure of the eight directed pairings has the same orbits as
the semigroup of words. For each step we retain an explicit inverse. -/
namespace Bolza.Quasi.Mirrors.Oct
open Relation
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem path_append (l m : List (Fin 8)) (z : ℂ) :
    path (l ++ m) z = path l (path m z) := by
  induction l with
  | nil => rfl
  | cons j t ih => simp only [List.cons_append,path,ih]

theorem two_paths {z w : ℂ} (a : EqvGen Step z w) :
    ∃ l m : List (Fin 8), path l z = w ∧ path m w = z := by
  induction a with
  | rel _ _ t =>
    obtain ⟨j,h,rfl⟩ := t
    exact ⟨[j+4],[j],move_undo j h,rfl⟩
  | refl => exact ⟨[],[],rfl,rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨l,m,b,c⟩ := ih
    exact ⟨m,l,c,b⟩
  | trans _ _ _ _ _ ih kh =>
    obtain ⟨l,m,b,c⟩ := ih
    obtain ⟨s,t,d,e⟩ := kh
    exact ⟨s ++ l,m ++ t,by rw [path_append,b,d],by rw [path_append,e,c]⟩

theorem word_iff {z w : ℂ} (hz : ‖z‖ < 1) :
    EqvGen Step z w ↔ ∃ l : List (Fin 8), path l z = w := by
  constructor
  · intro a
    obtain ⟨l,_,b,_⟩ := two_paths a
    exact ⟨l,b⟩
  · rintro ⟨l,rfl⟩
    exact .symm _ _ (path_chain l hz)

#print axioms word_iff
end Bolza.Quasi.Mirrors.Oct
