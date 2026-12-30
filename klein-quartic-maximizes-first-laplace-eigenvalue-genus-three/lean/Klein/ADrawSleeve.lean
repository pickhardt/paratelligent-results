import ADrawRoute

/-! Picking the angular origin independently on the two boundary circles.
No hypothesis orders the marked endpoints. Disjointness forces strict
separation after cutting each angular circle at its first strand. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

open Set
structure Sleeve (C : Cycles l) (c q : Mark.L) (rank : ℕ → ℕ) where
  chart : ℕ → ℝ → ℝ → C.Point
  lift : ℕ → ℕ → ℝ → ℝ
  time : ℕ → ℕ → ℝ → ℝ
  cont : ∀ p ∈ c, ∀ t ∈ q, cross t p = true → ContinuousOn (lift p t) (Icc 0 1)
  actual : ∀ p ∈ c, ∀ t ∈ q, cross t p = true → ∀ s ∈ Icc (0:ℝ) 1,
    C.path (rank t) (time p t s) = chart p s (Int.fract (lift p t s))

namespace Sleeve
variable (a : Sleeve C c q rank) (n : Primitive.Named g c q) (m : Match C.surface g c q rank)

def offsetAt (p : ℕ) (s : ℝ) :=
  (1-s)*Int.fract (a.lift p (low q p) 0) + s*Int.fract (a.lift p (low q p) 1)

def phase (p t : ℕ) (s : ℝ) := a.lift p t s - a.offsetAt p s

theorem recover (p t : ℕ) (s : ℝ) :
    Int.fract (Int.fract (a.phase p t s) + a.offsetAt p s) = Int.fract (a.lift p t s) := by
  rw [Int.fract_eq_fract]
  refine ⟨-⌊a.phase p t s⌋,?_⟩
  rw [Int.cast_neg,←Int.fract_sub_self]
  unfold phase
  ring

include n m in
theorem ordered (p : ℕ) (hp : p ∈ c) (s : ℝ) (h : s = 0 ∨ s = 1) :
    Int.fract (a.phase p (low q p) s) < Int.fract (a.phase p (high q p) s) := by
  obtain ⟨hl,hr,ne,cl,cr,_⟩ := two n p hp
  have l0 : Int.fract (a.phase p (low q p) s) = 0 := by
    have e : a.offsetAt p s = Int.fract (a.lift p (low q p) s) := by
      rcases h with rfl|rfl <;> simp [offsetAt]
    rw [phase,e,show ∀ x : ℝ, x - Int.fract x = ⌊x⌋ from
      fun x => by rw [Int.fract]; ring,Int.fract_floor]
  refine lt_of_le_of_ne (l0.le.trans (Int.fract_nonneg _)) ?_
  intro h0
  have h1 : Int.fract (a.lift p (low q p) s) = Int.fract (a.lift p (high q p) s) := by
    rw [← a.recover,← a.recover p (high q p),h0]
  have hs : s ∈ Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> simp
  have sub := (layoutFacts m.layout).2.2.2.1
  have d : rank (low q p) ≠ rank (high q p) := fun e => ne (m.inject (sub hl) (sub hr) e)
  have eq := a.actual p hp _ hl cl s hs
  rw [h1, ← a.actual p hp _ hr cr s hs] at eq
  exact (Nat.ne_of_gt ((C.surface.incidence _ _ d).mpr ⟨_,_,eq⟩)) (m.disjoint hl hr)

def tracks : Tracks C.surface c q rank where
  chart p s z := a.chart p s (Int.fract (z+a.offsetAt p s))
  phase := a.phase
  time := a.time
  cont p hp t ht h := (a.cont p hp t ht h).sub
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  actual p hp t ht h s hs := by rw [a.recover]; exact a.actual p hp t ht h s hs
  incoming p hp := a.ordered n m p hp 0 (Or.inl rfl)
  outgoing p hp := a.ordered n m p hp 1 (Or.inr rfl)

#print axioms tracks
end Sleeve
end
end Klein.Pants.Weave.Paving
