import ADrawBalance

/-! Recover all signs from one chosen intersection of each circuit. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

namespace Traverse
open Routing

variable (a : Traverse B T z (circuitOf c t) t)

/-- Only the sign on the designated first positive edge is needed. -/
def AtOne : Prop :=
  let p := name c (witness (circuitOf c t))
  ∀ v ∈ C.toFamily.pairs (rank t) (rank p),
    a.dir * (B.dir p * C.toFamily.sign (rank t) (rank p) v) = 1

variable (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
  (ht : t ∈ g) (tc : t ∉ c)

include n m ht tc in
theorem multiplicity (p : ℕ) (hp : p ∈ c) :
    (C.toFamily.pairs (rank t) (rank p)).card = (flow c (circuitOf c t) p).natAbs := by
  rw [← C.card,m.meets t ht p ((layoutFacts m.layout).2.2.1 hp)]
  exact ((routeFacts n).2.2 t ht tc p hp).symm

theorem pair (p : ℕ) :
    form (a.dir • C.v (rank t)) (B.side p) = a.dir * (B.dir p *
      ∑ v ∈ C.toFamily.pairs (rank t) (rank p), C.toFamily.sign (rank t) (rank p) v) := by
  rw [C.poincare]
  change form (a.dir • C.v (rank t)) (B.dir p • C.v (rank p)) = _
  rw [map_zsmul form,app_z,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  rfl

include n m ht tc in
theorem directedOf (b : Balanced B) (h : a.AtOne) : a.Directed := by
  let i := circuitOf c t
  let p := name c (witness i)
  have cp := (columns n).2.2 i
  have count : (C.toFamily.pairs (rank t) (rank p)).card = 1 :=
    (multiplicity n m ht tc _ cp.1).trans (by rw [cp.2];rfl)
  have one : form (a.dir • C.v (rank t)) (B.side p) = 1 := by
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp count
    rw [a.pair,hv,Finset.sum_singleton]
    exact h v (by rw [hv];simp)
  have off (u : ℕ) (hu : u ∈ c) (zero : flow c i u = 0) :
      form (a.dir • C.v (rank t)) (B.side u) = 0 := by
    have x : (C.toFamily.pairs (rank t) (rank u)).card = 0 :=
      (multiplicity n m ht tc _ hu).trans (by rw [zero];rfl)
    rw [a.pair,Finset.card_eq_zero.mp x,Finset.sum_empty,mul_zero,mul_zero]
  intro u hu v hv
  have k := determine b n i _ off one u hu
  have cp' := (layoutFacts m.layout).2.2.1 hu
  have hc := m.meets t ht u cp'
  rw [C.card] at hc
  split at hc
  · obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
    rw [hw,Finset.mem_singleton] at hv
    subst w
    rw [a.pair,hw,Finset.sum_singleton] at k
    exact k
  · rw [Finset.card_eq_zero.mp hc] at hv
    simp at hv

#print axioms directedOf
end Traverse
end
end Klein.Pants.Weave.Paving
