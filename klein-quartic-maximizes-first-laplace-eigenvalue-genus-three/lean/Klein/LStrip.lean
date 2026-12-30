import LGrid
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell a b c : ℝ}
abbrev Axes (a b c : ℝ) := ∀ i, Axis.Crossing (sizes a b c i/2)
  (sizes a b c (start i)/2) (sizes a b c (stop i)/2)

/-- An entry uses an oriented normal, and a position along one
fundamental segment of the oriented axis. -/
structure Marks where
  lifts : Lifts
  side : ℕ → Bool
  arcID : ℕ → Fin 8
  along : ℕ → ℝ
  valid : ∀ n ∈ lifts.active, along n ∈ Icc (0:ℝ) 1
  sector : Tag → ℕ → Bool × Bool

namespace Marks
variable (z : Marks)
def stripPt (l : ℝ) (n : ℕ) : Plane :=
  (coord (z.side n) (z.lifts.index n) (z.lifts.arg n),
    Fermi.t l (z.arcID n) (z.along n))
def pairPt (t : Tag) (n : ℕ) : Plane :=
  (coord (z.sector t n).1 (z.lifts.index (z.lifts.first t n)) (z.lifts.arg (z.lifts.first t n)),
    coord (z.sector t n).2 (z.lifts.index (z.lifts.second t n)) (z.lifts.arg (z.lifts.second t n)))
def onAxis (i : Fin 3) : Set ℕ := {n | n ∈ z.lifts.active ∧ z.lifts.color n = i}
def cyclic (l : ℝ) (u : Projection μ ell) (i : Fin 3) (x : X) : Prop :=
  BijOn (z.stripPt l) (z.onAxis i)
    {p | p ∈ Icc (-2.5:ℝ) 2.5 ×ˢ Icc 0 l ∧ u.proj (Fermi.plane p.1 p.2) = x}
def face (w : Axis.Crossing a b c) (u : Projection μ ell) (t : Tag) (x : X) : Prop :=
  BijOn (z.pairPt t) ↑(z.lifts.retain t)
    {p | p ∈ Icc (-2.5:ℝ) 2.5 ×ˢ Icc (-2.5:ℝ) 2.5 ∧ u.proj (spatial w p.1 p.2) = x}
end Marks

namespace Marks
variable {l : ℝ} {u : Projection μ ell} {x : X} (z : Marks)

def tiles (hl : l/2 ∈ box) (he : 3.92932 < ell) {i : ℕ} (hi : i ∈ Finset.range 15)
    (j : Bool × Fin 8) := Fermi.patch j.1 j.2 hl he hi

theorem strip_sum (k : Fin 3 × ℕ) (h : ℝ → ℝ) (hl : l/2 ∈ box)
    (he : 3.92932 < ell) (hi : k.2 ∈ Finset.range 15)
    (A : z.cyclic l u k.1 x) (reg : ∀ j, ∀ p ∈ Q,
      (tiles hl he hi j).f u p = x → p ∈ inside) :
    (∑ n ∈ z.lifts.active, if (z.lifts.color n,z.lifts.index n) = k
      then h (z.lifts.arg n) else 0) =
    ∑ j, (tiles hl he hi j).push u (fun p => h p.1) x := by
  have pos : 0 < l := by linarith only [hl.1]
  refine sheets_eq u (tiles hl he hi) z.lifts.active
    (fun n => (z.lifts.color n,z.lifts.index n)) k
    (fun n => (z.side n,z.arcID n)) (fun n => (z.lifts.arg n,z.along n))
    (fun p => h p.1) reg ?_ ?_ ?_
  · intro n hn e
    have a := A.mapsTo (show n ∈ z.onAxis k.1 from ⟨hn,congrArg Prod.fst e⟩)
    refine ⟨⟨(z.lifts.cell n hn).2,z.valid n hn⟩,?_⟩
    have d : z.lifts.index n = k.2 := congrArg Prod.snd e
    change u.proj (Fermi.plane (coord (z.side n) k.2 (z.lifts.arg n))
      (Fermi.t l (z.arcID n) (z.along n))) = x
    rw [← d];exact a.2
  · intro n hn m hm e f g v
    apply A.injOn (show n ∈ z.onAxis k.1 from ⟨hn,congrArg Prod.fst e⟩)
      (show m ∈ z.onAxis k.1 from ⟨hm,congrArg Prod.fst f⟩)
    obtain ⟨g₁,g₂⟩ := Prod.mk.inj g
    obtain ⟨v₁,v₂⟩ := Prod.mk.inj v
    have q : z.lifts.index n = z.lifts.index m := congrArg Prod.snd (e.trans f.symm)
    rw [stripPt,stripPt,g₁,g₂,v₁,v₂,q]
  · intro j p hp e
    let y : Plane := (coord j.1 k.2 p.1,Fermi.t l j.2 p.2)
    obtain ⟨n,⟨hn,lc⟩,d⟩ := A.surjOn (show y ∈
      {p : Plane | p ∈ Icc (-2.5:ℝ) 2.5 ×ˢ Icc 0 l ∧ u.proj (Fermi.plane p.1 p.2) = x}
      from ⟨⟨extent _ hi hp.1,segment pos _ hp.2⟩,e⟩)
    have eq : z.stripPt l n = y := d
    obtain ⟨ai,si,ui⟩ := decode (z.lifts.cell n hn).2 hp.1
      (show coord (z.side n) (z.lifts.index n) (z.lifts.arg n) = coord j.1 k.2 p.1 from congrArg Prod.fst eq)
    obtain ⟨aj,uj⟩ := arc pos (z.valid n hn) hp.2
      (show Fermi.t l (z.arcID n) (z.along n) = Fermi.t l j.2 p.2 from congrArg Prod.snd eq)
    exact ⟨n,hn,Prod.ext lc ai,Prod.ext si aj,Prod.ext ui uj⟩

#print axioms strip_sum
end Marks

end Patches
end
end Klein.Spline.Deck
