import MTransit
import MReversal
import HReflect
import ADrawCuts

/-! Choose directions before developing the pants. An overall reversal
is allowed to match the choice of sheet. Each transverse curve gets its
own lifted pant data, independently of the other curves. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

def directions (n : Primitive.Named g c q) (m : Match C.surface g c q rank) :=
  Classical.choose (signed_table n m)

structure PiecesOn (a : Anchored D) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  connector : Connector D c rank
  reversal : ℤ
  unit : Mark.Sign reversal
  oriented : ∀ p ∈ c, connector.dir p = reversal * directions n m p
  panels : ∀ j : Fin 7, Panels connector x (Strip.index j)
  mirror : MirrorWords connector
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  arc : ∀ t ∈ g, t ∉ c → Transit a connector t
  follows : ∀ t, ∀ ht : t ∈ g, ∀ tc : t ∉ c, (arc t ht tc).dir = reversal * directions n m t

variable {n : Primitive.Named g c q} {m : Match C.surface g c q rank} {x : Point}

namespace PiecesOn
variable (P : PiecesOn a n m x)

def winding (t : ℕ) : Lift :=
  if h : t ∈ g ∧ t ∉ c then (P.arc t h.1 h.2).turn else 0

theorem active {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) :
    P.winding t = (P.arc t ht tc).turn := dif_pos ⟨ht,tc⟩

theorem incidence (J : Frames a) (j : Fin 7) (p : ℕ) (hp : p ∈ c) :
    form (D.ab (P.connector.start j)) (P.connector.side p) = flow c j p := by
  obtain ⟨t,ht,tc,rfl⟩ := (routeFacts n).1 j
  rw [(P.arc t ht tc).incidence J n m ht tc hp, P.follows, Connector.side, P.oriented _ hp]
  have e : SignedTable C.surface g c rank (directions n m) := Classical.choose_spec (signed_table n m)
  rcases P.unit with u|u <;>
    simp only [u,one_mul,neg_one_mul,neg_smul,map_neg,AddMonoidHom.neg_apply,neg_neg] <;>
    exact e.reads t ht tc p hp

def stems (J : Frames a) : P.connector.Stems :=
  P.connector.stemsOf n (fun j hj => P.incidence J ⟨j,hj⟩)

def Together : Prop :=
  ∀ p ∈ c, ∀ t ∈ q, ∀ u ∈ q, p ∈ itineraryOf c t → p ∈ itineraryOf c u →
    P.winding t p = P.winding u p

def common (p : ℕ) := P.winding (low q p) p

theorem uses (n : Primitive.Named g c q) {t p : ℕ} (ht : t ∈ g) (tc : t ∉ c)
    (hp : p ∈ c) (h : cross t p = true) : p ∈ itineraryOf c t := by
  by_contra bad
  have e := ((Strip.check n).1 (circuitOf c t)).2.2 p hp bad
  have r := (routeFacts n).2.2 t ht tc p hp
  rw [e,h] at r
  contradiction

theorem aligned (h : P.Together) {t p : ℕ} (ht : t ∈ q) (hp : p ∈ itineraryOf c t) :
    P.common p = P.winding t p := by
  have pc := ((Strip.check n).1 (circuitOf c t)).2.1 hp
  obtain ⟨hl,_,_,cl,_,_⟩ := two n p pc
  have lg := (layoutFacts m.layout).2.2.2.1 hl
  exact h p pc _ hl _ ht (uses n lg ((verify n).2.2.2.1 _ hl).1 pc cl) hp

#print axioms aligned
#print axioms stems
end PiecesOn
end Joint
end
end Klein.Pants.Weave.Paving
