import HOuter
import HDModel
import HDDevelop
import HDDeck
import GDegree
import HHomology

/-! # From the classified primitive graph to a marked metric case

The atlas and its Beltrami projection are fixed before the competitor
is chosen. On a competitor the input is a point in an arbitrary lift
of the gluing coordinates, with an individual word per retained
primitive. The final point is constructed after the homological
argument has produced a common set of turns. -/
namespace Klein.Pants
open Mark
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

abbrev Report (Q : L → L → L → (ℕ → ℕ) → Pf.Matrix → Prop) :=
  ∃ g c q rank n, Named g c q ∧ (∀ j ∈ g, rank j < 19) ∧ Q g c q rank n ∧ Common g c q n

variable {X E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {l : ℕ → ℝ}

structure Atlas (M : Type) (K : X) (model : E → X) where
  P : E → M
  forget : M → X
  origin : model 0 = K
  agrees : ∀ h, ‖h‖ ≤ 0.065 → forget (P h) = model h
  C : FenchelNielsen M
  deck : TwistLaw C forget
  J : E ≃L[ℝ] (Fin 12 → ℝ)
  continuous : ContinuousOn (C.coord ∘ P) (Metric.closedBall (0:E) 0.14)
  derivative : HasFDerivAt (C.coord ∘ P) (J : E →L[ℝ] (Fin 12 → ℝ)) 0
  length : ℝ
  regular : Regular length (C.coord (P 0))
  outer : ∀ h : E, 0.065 ≤ ‖h‖ → ‖h‖ ≤ 0.14 →
    Nonempty (Core.Annulus ‖h‖ length (C.coord (P h)))

namespace Atlas
variable (a : Atlas M K model)

def Words (x : X) (l : ℕ → ℝ) (g c q : L) (rank : ℕ → ℕ) (n : Pf.Matrix) : Prop :=
  ∃ p : M, a.forget p = x ∧ Nonempty
    (Development a.length (a.C.coord (a.P 0)) (a.C.coord p) l g c q rank n a.regular)

theorem recover (raw : Report (a.Words x l)) :
    ∃ b : MetricCase X M E K x l, ∀ h, ‖h‖ ≤ 0.065 → b.forget (b.P h) = model h := by
  obtain ⟨g,c,q,rank,n,named,early,⟨p,hp,⟨d⟩⟩,common⟩ := raw
  obtain ⟨m,endpoint⟩ := d.endpoint named early a.regular.ref common
  obtain ⟨t,coord,same⟩ := a.deck.lift p m
  rw [← coord] at endpoint
  exact ⟨{
    P := a.P
    forget := a.forget
    base := (a.agrees 0 (by rw [norm_zero]; norm_num)).trans a.origin
    target := t
    finish := same.trans hp
    C := a.C
    J := a.J
    continuous := a.continuous
    derivative := a.derivative
    L := a.length
    reference := a.regular.ref
    marked := endpoint
    trial := fun h lo hi => (a.outer h lo hi).map Core.Annulus.trial },a.agrees⟩

theorem marking {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop}
    (u : Primitive.Geometry lam l torus)
    (gap : 2.617 ≤ lam) (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l)
    (hi : l 18 < 4.19) (free : Free torus) (charts : u.Charts (a.Words x l))
    (rigid : Rigid (first19 u.label)) :
    ∃ b : MetricCase X M E K x l, ∀ h, ‖h‖ ≤ 0.065 → b.forget (b.P h) = model h :=
  a.recover (x:=x) (l:=l) (u.mark gap sys sorted hi free charts rigid)

#print axioms recover
#print axioms marking
end Atlas
end
end Klein.Pants
