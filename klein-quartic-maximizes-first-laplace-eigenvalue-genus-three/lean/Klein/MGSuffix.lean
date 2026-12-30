import LGCuts

/-! # Products over the cut itinerary

Use the remaining list as a vertex label. A condition on a single
transition is imposed at each split of the circuit, including the
first and last transitions. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}


def Steps (w : Mark.L) (P : ℕ → Mark.L → Prop) :=
  ∀ b p r, w = b ++ p :: r → P p r

theorem Steps.head {p : ℕ} {r : Mark.L} {P} (s : Steps (p :: r) P) : P p r :=
  s [] p r rfl
theorem Steps.tail {p : ℕ} {r : Mark.L} {P} (s : Steps (p :: r) P) : Steps r P :=
  fun b i t h => s (p :: b) i t (congrArg (List.cons p) h)

theorem Steps.map (f : ℕ → ℕ) {w : Mark.L} {P} (s : Steps (w.map f) P) :
    Steps w (fun p r => P (f p) (r.map f)) := by
  rintro b i r rfl
  exact s (b.map f) _ _ (by rw [List.map_append,List.map_cons])

def back (w : Mark.L) (p : ℕ) := w.dropWhile (· != p)

theorem suffix (w : Mark.L) (nd : w.Nodup) :
    Steps w (fun p r => back w p = p::r) := by
  induction w with
  | nil =>
    intro b p r e
    have a := congrArg List.length e
    simp at a
    omega
  | cons i w ih =>
    intro b p r e
    obtain ⟨h,nd'⟩ := List.nodup_cons.mp nd
    cases b with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      rw [e.1,e.2];simp [back]
    | cons k b =>
      have er := (List.cons.inj e).2
      have ne : i ≠ p := by
        intro he
        apply h
        rw [er,he]
        simp
      have v : back (i :: w) p = back w p := by simp [back,ne]
      exact v.trans (ih nd' b p r er)

variable {G : Type} [Group G]

def route (f : ℕ → G) (w : Mark.L) := (w.map f).prod

@[simp] theorem rCons (f : ℕ → G) (p : ℕ) (w : Mark.L) :
    route f (p::w) = f p * route f w := rfl

theorem transport (f a b : ℕ → G) (w : Mark.L)
    (s : Steps w (fun p r => route f (p::r) * a p = b p * route f (p::r))) :
    route f w * route a w = route (fun p => b p * f p) w := by
  induction w with
  | nil => simp [route]
  | cons p w h =>
    rw [rCons a,← mul_assoc,s.head,rCons f,← mul_assoc (b p),mul_assoc _ (route f w),
      h s.tail,rCons]

theorem telescope (f : ℕ → G) (z : Mark.L → G) (w : Mark.L)
    (s : Steps w (fun p r => z (p::r) = f p * z r)) :
    z w = route f w * z [] := by
  induction w with
  | nil => simp [route]
  | cons p w h => rw [s.head,h s.tail,rCons,mul_assoc]

#print axioms transport
end Paving
end
end Klein.Pants.Weave
