import ADrawCover
import ADrawRoute

/-! Recover the deck changes from common lifts of the two endpoints.
A tile gate is an actual point on the covering hyperboloid. Its gauge
relative to the chosen section is determined by freeness. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}


namespace Coding
variable (a : Coding D)
def gate (x : C.Point) (P : Space) : D.Γ := by
  classical
  exact if h : ∃ u, C.act a.origin (a.identify u) P = a.sectionPt x then
    Classical.choose h else 1

def Over (x : C.Point) (P : Space) :=
  upper P ∧ C.proj a.origin P = x

theorem aligned {x : C.Point} {P : Space} (h : a.Over x P) :
    C.act a.origin (a.identify (a.gate x P)) P = a.sectionPt x := by
  have e : ∃ u, C.act a.origin (a.identify u) P = a.sectionPt x := by
    obtain ⟨w,t⟩ := C.orbit a.origin P _ h.1 (a.normalized x) (h.2.trans (a.sectionProj x).symm)
    exact ⟨a.identify.symm w,by rw [Equiv.apply_symm_apply,t]⟩
  rw [gate,dif_pos e]
  exact Classical.choose_spec e

theorem locate {i : ℕ} {s : ℝ} {P : Space} {v : D.Γ} (h : a.Over (C.path i s) P)
    (eq : C.act a.origin (a.identify v) P = a.lifted i s) :
    a.sheet i s * a.gate (C.path i s) P = v := by
  apply a.identify.injective
  apply a.free P h.1
  dsimp only
  rw [a.compose,a.aligned h,a.atPoint,eq]

def Link (i : ℕ) (s t : ℝ) (P Q : Space) (step : D.Γ) :=
  a.Over (C.path i s) P ∧ a.Over (C.path i t) Q ∧
  ∃ w : D.Γ, C.act a.origin (a.identify w) P = a.lifted i s ∧
    C.act a.origin (a.identify w) (C.act a.origin (a.identify step) Q) = a.lifted i t

theorem passage {i : ℕ} {s t : ℝ} {P Q : Space} {step : D.Γ} (h : a.Link i s t P Q step) :
    a.change i s t * a.gate (C.path i t) Q = a.gate (C.path i s) P * step := by
  obtain ⟨x,y,w,u,v⟩ := h
  rw [← a.compose] at v
  rw [change,mul_assoc,a.locate y v,←a.locate x u,←mul_assoc,inv_mul_cancel_left]

#print axioms passage
end Coding
end
end Klein.Pants.Weave.Paving
