import MBanks

/-! # Sufficient data from an actual cut
The local arc law is restricted to embedded portions in one named
pant. The succession of crossings follows from clock times and the
one-sided labels at each crossing. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {t p k : ℕ} {e : ℤ} {J : Frames a}
  {n : Primitive.Named g c q} {m : Match C.surface g c q rank} {x : Point}

theorem chronology {label : C.Point → Fin 4} (L : BanksAt a rank c t e label)
    (J : Frames a) (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19)
    (ht : t ∈ g) (tc : t ∉ c) (sg : Mark.Sign e)
    (hp : p ∈ itineraryOf c t) (hk : k ∈ itineraryOf c t) :
    Before (itineraryOf c t) (clockAt C rank c t e) p k ↔
    p = prev (itineraryOf c t) k := by
  let w := itineraryOf c t
  let f := clockAt C rank c t e
  let j := circuitOf c t
  have forward (r) (hr : r ∈ w) (b : Before w f r k) : r = prev w k := by
    have A := portion n m sys short ht tc sg hr hk b
    have u : k = next w r := (by_pant n j hr hk).mp (L.inside J sg hr hk A).1
    rw [u]
    exact (rotates n j r hr).2.1.symm
  refine ⟨forward p hp,fun h => ?_⟩
  obtain ⟨r,hr,b⟩ := previous_exists hk
    ⟨_,(rotates n j k hk).2.2,(prev_other n j hk).1⟩ (clock_head C rank c t e)
    (fun _ hi => (clock_range n m ht tc sg hi).1) (clock_inj n m ht tc sg)
  rw [show p = r from h.trans (forward r hr b).symm]
  exact b

/-- A local classification statement for individual embedded arcs.
This is where the simple-arc theorem on a pair of pants enters.
The condition on the interior specifies which pant contains the arc. -/
def ArcLaw (J : Frames a) (B : Connector D c rank) (t : ℕ) (e : ℤ)
    (label : C.Point → Fin 4) : Prop :=
  letI := quotient a
  let j := circuitOf c t
  ∀ p ∈ itineraryOf c t, ∀ k ∈ itineraryOf c t, ∀ r s,
    Portion C rank c t e p k r s →
    (Rim.sink c j p).1 = (Rim.source c j k).1 →
    (∀ z ∈ interval e r s, label (C.path (rank t) z) = (Rim.sink c j p).1) →
    Slides J (rank t) (rank p) (rank k) ((B.segment j p)⁻¹ * B.arm j p) (B.arm j k) r s

theorem ArcLaw.sliding {label : C.Point → Fin 4} (law : ArcLaw J B t e label)
    (L : BanksAt a rank c t e label) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (sys : ∀ i, 3.92932 < l i)
    (short : ∀ i < 19, l i < 4.19) (ht : t ∈ g) (tc : t ∉ c)
    (sg : Mark.Sign e) (hk : k ∈ itineraryOf c t) : Sliding J B t e k := by
  let w := itineraryOf c t
  let p := prev w k
  let j := circuitOf c t
  have hp : p ∈ w := (rotates n j k hk).2.2
  have b := (chronology L J n m sys short ht tc sg hp hk).mpr rfl
  have A := portion n m sys short ht tc sg hp hk b
  obtain ⟨same,inside⟩ := L.inside J sg hp hk A
  letI := quotient a
  have u := law p hp k hk _ _ A same inside
  have wrap : (back (itineraryOf c t) (prev (itineraryOf c t) k)).tail = [] ↔
      k = (itineraryOf c t).headD 0 := wrap_iff n j hk
  unfold Sliding SlideAt
  dsimp only
  simp only [previousTime,wrap]
  exact u

structure ActualCut (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  template : Template D
  panels : ∀ j : Fin 7, Panels (template.connector n m) x (Strip.index j)
  reflection : LocalReflection J (template.connector n m)
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  label : C.Point → Fin 4
  banks : ∀ t ∈ g, t ∉ c → BanksAt a rank c t (template.reversal * directions n m t) label
  arcs : ∀ t ∈ g, t ∉ c →
    ArcLaw J (template.connector n m) t (template.reversal * directions n m t) label

def ActualCut.cut (A : ActualCut J n m x) (sys : ∀ i, 3.92932 < l i)
    (short : ∀ i < 19, l i < 4.19) : CutOn J n m x where
  template := A.template
  panels := A.panels
  reflection := A.reflection
  lengths := A.lengths
  slide t ht tc _ hk := (A.arcs t ht tc).sliding (A.banks t ht tc) n m sys short ht tc
    (signedDir A.template.unit (dir_unit n m ht)) hk

def ActualCut.words (A : ActualCut J n m x) (sys : ∀ i, 3.92932 < l i)
    (short : ∀ i < 19, l i < 4.19) : PantsWords D n m x :=
  (A.cut sys short).words sys short

#print axioms chronology
#print axioms ActualCut.words
end Joint
end
end Klein.Pants.Weave.Paving
