import ADrawFlight
import ADrawNeutral

/-! Each of the seven routes occurs among the thirteen curves that are
not cuffs. Signed transverse crossings of any one representative per
route suffice to recover the stem data of every connector. -/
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
variable (a : Traverse B T z j t) (n : Primitive.Named g c q) (m : Match C.surface g c q rank)

def Directed : Prop :=
  ∀ p ∈ c, ∀ v ∈ C.toFamily.pairs (rank t) (rank p),
    a.dir * (B.dir p * C.toFamily.sign (rank t) (rank p) v) = flow c j p

include n m in
theorem signed (ht : t ∈ g) (tc : t ∉ c) (hj : (circuitOf c t).val = j)
    (d : a.Directed) (p : ℕ) (hp : p ∈ c) :
    form (a.dir • C.v (rank t)) (B.side p) = flow c j p := by
  have cp := (layoutFacts m.layout).2.2.1 hp
  have hc := m.meets t ht p cp
  rw [C.card] at hc
  change form (a.dir • C.v (rank t)) (B.dir p • C.v (rank p)) = _
  rw [map_zsmul form,app_z,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  change a.dir * (B.dir p * intersection _ _) = _
  rw [← C.poincare]
  split at hc
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
    rw [hv,Finset.sum_singleton]
    exact d p hp v (by rw [hv];simp)
  · rename_i h
    have e := (routeFacts n).2.2 t ht tc p hp
    rw [hj,if_neg h] at e
    simp [Finset.card_eq_zero.mp hc,Int.natAbs_eq_zero.mp e]

include n m in
theorem read (ht : t ∈ g) (tc : t ∉ c) (hj : (circuitOf c t).val = j)
    (d : a.Directed) (p : ℕ) (hp : p ∈ c) :
    form (D.ab (B.start j)) (B.side p) = flow c j p := by
  have e := ((Strip.check n).1 (circuitOf c t)).2.1
  have h := (routeFacts n).2.1 (circuitOf c t)
  rw [hj] at e h
  change slots c j ⊆ c at e
  rw [Connector.start,← B.noTwist m j (T.turns t) p hp _ e,a.homology h]
  exact a.signed n m ht tc hj d p hp

end Traverse

def Traversals (B : Connector D c rank) (T : Tracks C.surface c q rank)
    (z : Coding D) (g : Mark.L) :=
  ∀ t ∈ g, t ∉ c → Traverse B T z (circuitOf c t) t

namespace Traversals
variable (w : Traversals B T z g)

def Oriented : Prop :=
  ∀ j : Fin 7, ∃ t, ∃ h : t ∈ g, ∃ k : t ∉ c, circuitOf c t = j ∧ (w t h k).Directed

def stems (n : Primitive.Named g c q) (m : Match C.surface g c q rank) (d : w.Oriented) :
    B.Stems := B.stemsOf n (by
  intro j hj p hp
  obtain ⟨t,ht,tc,r,u⟩ := d ⟨j,hj⟩
  have a := (w t ht tc).read n m ht tc rfl u p hp
  rw [r] at a
  exact a)

#print axioms stems
end Traversals
end
end Klein.Pants.Weave.Paving
