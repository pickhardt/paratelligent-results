import MCRelabel
/-! # The dual graph of a disjoint multicurve

A dart records which bank is crossed first. Reverse a walk by
reversing the order and changing banks. Signed intersection with
one cuff counts its darts algebraically. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

end Darts
namespace Passage
variable {v : ℕ → Coordinates} {c : L} {g : ℕ → Bool → ℕ}

inductive Walk (c : L) (g : ℕ → Bool → ℕ) : ℕ → ℕ → List Flag → Prop
| nil (s : ℕ) : Walk c g s s []
| step {s t : ℕ} {f : Flag} {w : List Flag} (mem : f.1 ∈ c)
    (start : g f.1 f.2 = s) (rest : Walk c g (g f.1 (!f.2)) t w) :
    Walk c g s t (f::w)

def back (w : List Flag) := w.reverse.map (fun f => (f.1,!f.2))

theorem join {s t u : ℕ} {w h : List Flag} (a : Walk c g s t w) (b : Walk c g t u h) :
    Walk c g s u (w++h) := by
  induction a with
  | nil => exact b
  | step i q _ ih => exact .step i q (ih b)

theorem backwards {s t : ℕ} {w : List Flag} (a : Walk c g s t w) : Walk c g t s (back w) := by
  induction a with
  | nil => exact .nil _
  | @step s t f w i q _ ih =>
    rw [back,List.reverse_cons,List.map_append,List.map_singleton]
    apply join ih
    exact .step i rfl (by simp [q,Walk.nil])

def turn (f : Flag) : ℤ := if f.2 then -1 else 1
def count (j : ℕ) (f : Flag) := if f.1 = j then turn f else 0

theorem incidence (n : c.Nodup) (f : Flag) (h : f.1 ∈ c) :
    (c.map (fun j => count j f)).sum = turn f := by
  induction c with
  | nil => contradiction
  | cons j t ih =>
    obtain ⟨nn,nd⟩ := List.nodup_cons.mp n
    by_cases e : f.1 = j
    · rw [← e] at nn
      have z : ∀ x ∈ t, count x f = 0 := by
        intro x hx
        exact if_neg (fun q : f.1 = x => nn (q.symm ▸ hx))
      have a : (t.map (fun j => count j f)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
        exact z u hu
      rw [List.map_cons,List.sum_cons,a,add_zero]
      exact if_pos e
    · rw [List.map_cons,List.sum_cons,ih nd ((List.mem_cons.mp h).resolve_left e)]
      simp [count,e]

theorem evaluate (n : c.Nodup) {s t : ℕ} {w : List Flag} (a : Walk c g s t w) :
    (c.map (fun j => (w.map (count j)).sum)).sum = (w.map turn).sum := by
  induction a with
  | nil => simp
  | @step s t f w h _ _ ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [List.sum_map_add,incidence n f h, ih]

theorem parity (w : List Flag) : (w.map turn).sum % 2 = (w.length:ℤ) % 2 := by
  induction w with
  | nil => rfl
  | cons f w h =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,turn]
    split <;> omega

#print axioms evaluate
end Passage
end
end Klein.Primitive.Lifted
