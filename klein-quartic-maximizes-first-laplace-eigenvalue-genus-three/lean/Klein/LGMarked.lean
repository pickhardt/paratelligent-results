import LGLanes
import LGSeven

/-! # Recognition from conjugacy of the actual deck elements

An unsigned free homotopy comparison is enough. Algebraic signs and
the support on the six cuffs follow from the deck class, since
every relevant short curve crosses each cuff at most once. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ} {x : Point}

structure Marked (a : Surface l) (g c q : Mark.L) (rank : ℕ → ℕ) (x : Point) where
  deck : Deck a
  tours : Tours deck c rank
  reflection : tours.Reflection
  assembly : Development.Seven tours x
  lanes : Lanes a c q rank
  triangle : ℕ → Lift
  circuit : ℕ → Fin 7
  itinerary : ∀ t ∈ g, t ∉ c → ∃ u : deck.Γ, ∃ e, Mark.Sign e ∧
    tours.word (circuit t) (lanes.travel circuit triangle t) = u * deck.axis (rank t) ^ e * u⁻¹
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))

namespace Marked
variable (b : Marked a g c q rank x) (n : Primitive.Named g c q) (m : Match a g c q rank)
def travel := b.lanes.travel b.circuit b.triangle

include n m in
theorem hit (t : ℕ) (ht : t ∈ g) (tc : t ∉ c) (p : ℕ) (hp : p ∈ c) :
    (flow c (b.circuit t) p).natAbs = a.meet (rank t) (rank p) := by
  have g' := (layoutFacts m.layout).2.2.1 hp
  have u : a.meet (rank t) (rank p) ≤ 1 := by rw [m.meets _ ht _ g'];split <;> decide
  obtain ⟨w,e,he,k⟩ := b.itinerary t ht tc
  have h := b.tours.read n m _ (b.circuit t).isLt (b.lanes.travel b.circuit b.triangle t) p hp
  rw [k,b.deck.ab_conj,b.deck.ab_power] at h
  change form (e • (b.deck.H (b.deck.axis _)).toAdd)
    (b.tours.direction p • a.v (rank p)) = _ at h
  rw [b.deck.axial,map_zsmul,map_zsmul,app_z] at h
  rw [← h,← a.absolute u]
  change (b.tours.direction p • e • intersection _ _).natAbs = _
  rcases he with rfl|rfl <;> rcases b.tours.sign _ hp with v|v <;> simp [v]

include n m in
theorem quad {t : ℕ} (ht : t ∈ q) : 4 ≤ (b.circuit t).val := by
  obtain ⟨tc,s⟩ := (verify n).2.2.2.1 _ ht
  obtain ⟨_,_,cg,qg,_⟩ := layoutFacts m.layout
  have u := unique n t (qg ht) tc (b.circuit t)
    (fun p hp => (b.hit n m t (qg ht) tc p hp).trans (m.meets _ (qg ht) _ (cg hp)))
  rw [u,which,if_neg (not_lt.mpr s)]
  omega

def cut (n : Primitive.Named g c q) (m : Match a g c q rank) (p : Positive x) :
    Cut (Integral.witness n) a g q rank x 1 where
  periods := b.tours.periods n m b.reflection p (Development.complete b.assembly)
  sections := b.lanes.sections
  boundaries := b.lengths
  orient := b.reflection.cuff n m
  circuit := b.circuit
  travel := b.travel
  hit := b.hit n m
  parity t _ _ := b.lanes.legal _ _ t
  closed t ht tc := by
    obtain ⟨u,e,he,v⟩ := b.itinerary t ht tc
    change b.deck.root (b.tours.word (b.circuit t) (b.lanes.travel b.circuit b.triangle t)) = _
    rw [v,b.deck.primitive _ u e he]
  displacement p hp t ht h := by
    simp only [travel,Lanes.travel,base,if_neg (not_lt.mpr (b.quad n m ht)),if_pos ht,
      Lanes.sections,Int.cast_add,Int.cast_zero,Int.cast_mul,Int.cast_ofNat,b.lanes.endpoint hp ht h]
    ring

#print axioms cut
end Marked

end
end Klein.Pants.Weave

