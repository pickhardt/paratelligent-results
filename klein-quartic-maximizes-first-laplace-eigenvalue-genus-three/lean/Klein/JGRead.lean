import JGPeriod
import JGAnchor

/-! # Individual itineraries on a cut surface

The circuit ID is measured on the pants graph before any reference
triangle is chosen. Its support is read on the original tracks.
All displacements are in half turns from incoming to outgoing seam.
For a quadrilateral the two offsets cancel, leaving twice the winding
of the normalized lift. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}

variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Double c} {x : Point} {z : ℤ}

structure Cut (d : Double c) (a : Surface l) (g q : Mark.L) (rank : ℕ → ℕ)
    (x : Point) (z : ℤ) where
  periods : Periods d a x z
  sections : Sections a c q rank
  boundaries : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  orient : ∀ p ∈ c, ∃ e : ℤ, Mark.Sign e ∧ periods.transport (a.v (rank p)) = e • d.cuff p
  circuit : ℕ → Fin 7
  travel : ℕ → Lift
  hit : ∀ t ∈ g, t ∉ c → ∀ p ∈ c,
    (flow c (circuit t).val p).natAbs = a.meet (rank t) (rank p)
  parity : ∀ t ∈ g, t ∉ c → Legal c (circuit t).val (travel t)
  closed : ∀ t ∈ g, t ∉ c → periods.root (circuit t).val (travel t) = rank t
  displacement : ∀ p ∈ c, ∀ t ∈ q, cross t p = true →
    (travel t p : ℝ) = 2*(sections.lifts p t 1 - sections.lifts p t 0)

namespace Cut
variable (b : Cut d a g q rank x z) (n : Primitive.Named g c q) (m : Match a g c q rank)
def shift := delta c b.travel
def actual (t : ℕ) := slide (offset c t) (b.shift t) c

include m n
theorem tag {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) :
    (b.circuit t).val = which (idOf c t) := by
  refine unique n t ht tc (b.circuit t) ?_
  intro p hp
  exact (b.hit t ht tc p hp).trans (m.meets t ht p ((layoutFacts m.layout).2.2.1 hp))

theorem legal {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) :
    Legal c (which (idOf c t)) (b.travel t) := by
  rw [← b.tag n m ht tc]
  exact b.parity t ht tc

theorem root {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) :
    b.periods.root (which (idOf c t)) (b.actual t) = rank t := by
  have h := (verify n).2.2.1 t ht tc
  have e := b.closed t ht tc
  rw [b.tag n m ht tc] at e
  refine (b.periods.support _ h _ _ ((valid _).slide _ _) (b.legal n m ht tc) ?_).trans e
  intro j hj
  unfold shift
  simp only [normalize _ (b.legal n m ht tc),if_pos (visited (r:=b.travel t) n h hj).1]

theorem coordinate {t : ℕ} (ht : t ∈ g) :
    ∃ e : ℤ, Mark.Sign e ∧ b.periods.transport (a.v (rank t)) = e • d.target t b.shift := by
  by_cases tc : t ∈ c
  · rw [Double.target,if_pos tc]
    exact b.orient _ tc
  have i := (verify n).2.2.1 _ ht tc
  have v : Legal c (which (idOf c t)) (b.actual t) := (valid _).slide _ _
  let k := b.periods.laps (which (idOf c t)) (b.actual t)
  have abs : k.natAbs = 1 := b.periods.primitive n i v
  have eq : Mark.Sign k := by unfold Mark.Sign;omega
  have a' := b.periods.homology _ (some_edge _ i) _ v
  rw [b.root n m ht tc] at a'
  refine ⟨k,eq,?_⟩
  rw [Double.target,if_neg tc]
  change _ = k • d.loop _ (b.actual t)
  rw [a',smul_smul]
  have h : k * k = 1 := by rcases eq with e|e <;> rw [e] <;> decide
  rw [show k * b.periods.laps _ (b.actual t) = 1 from h,one_smul]

def bands (n : Primitive.Named g c q) (m : Match a g c q rank) : Bands a c q rank b.shift where
  point := b.sections.chart
  periodic := b.sections.periodic
  old i t _ := b.sections.lifts i t 0
  new := b.sections.lifts
  reference := (b.sections.bands m).reference
  arcs p hp t ht ti := by
    obtain ⟨h,⟨k,e⟩,track⟩ := b.sections.regular p hp t ht ti
    have a' := b.displacement p hp t ht ti
    rw [e,add_sub_cancel_left] at a'
    have a'' : b.travel t p = 2*k := by exact_mod_cast a'
    have v := ((verify n).2.2.2.1 t ht).2
    have u : b.shift t p = k := by simp [shift,delta,a'',offset,not_lt.mpr v]
    exact ⟨continuousOn_const,h,rfl,by rw [u];exact e,track⟩

def sewing (n : Primitive.Named g c q) (m : Match a g c q rank) : Sewing a g c q rank (d.reference n (layoutFacts m.layout).2.1) z b.shift := by
  choose! f s e using fun t (h : t ∈ g) => b.coordinate n m h
  exact ⟨b.bands n m,b.periods.transport,b.periods.orientation,f,s,
    fun t ht => (e t ht).trans (congrArg (f t • ·)
      (d.transport n (layoutFacts m.layout).2.1 _ _ ht))⟩

#print axioms sewing
end Cut
end Weave
end
end Klein.Pants
