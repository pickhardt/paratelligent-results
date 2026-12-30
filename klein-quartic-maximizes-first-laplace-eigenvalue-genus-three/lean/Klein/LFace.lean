import LStrip
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

namespace Marks
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell a b c : ℝ}
  {w : Axis.Crossing a b c} {u : Projection μ ell} {x : X} (z : Marks)

def plates (w : Axis.Crossing a b c) (h : Face.supp a b c)
    (he : 3.92932 < ell) (k : ℕ × ℕ) (j : Bool × Bool) :=
  Face.patch w k j.1 j.2 h he

def position (t : Tag) (n : ℕ) :=
  (z.lifts.arg (z.lifts.first t n),z.lifts.arg (z.lifts.second t n))

theorem panel_sum (t : Tag) (k : ℕ × ℕ) (h : Plane → ℝ) (hbox : Face.supp a b c)
    (he : 3.92932 < ell) (hi : k ∈ Finset.range 15 ×ˢ Finset.range 15)
    (A : z.face w u t x) (reg : ∀ j, ∀ p ∈ Q,
      (plates w hbox he k j).f u p = x → p ∈ inside) :
    (∑ n ∈ z.lifts.retain t, if cell z.lifts t n = k then h (z.position t n) else 0) =
    ∑ j, (plates w hbox he k j).push u h x := by
  refine sheets_eq u (plates w hbox he k) (z.lifts.retain t) (cell z.lifts t) k
    (z.sector t) (z.position t) h reg ?_ ?_ ?_
  · intro n hn e
    have q := z.lifts.sheets t n hn
    refine ⟨⟨(z.lifts.cell _ q.1).2,(z.lifts.cell _ q.2).2⟩,?_⟩
    have f : z.lifts.index (z.lifts.first t n) = k.1 := congrArg Prod.fst e
    have s : z.lifts.index (z.lifts.second t n) = k.2 := congrArg Prod.snd e
    change u.proj (spatial w (coord (z.sector t n).1 k.1 (z.position t n).1)
      (coord (z.sector t n).2 k.2 (z.position t n).2)) = x
    rw [← f,← s];exact (A.mapsTo hn).2
  · intro n hn m hm e f g v
    apply A.injOn hn hm
    obtain ⟨i,j⟩ := Prod.mk.inj (e.trans f.symm)
    obtain ⟨y,r⟩ := Prod.mk.inj v
    rw [pairPt,pairPt,g,i,j,y,r]

  · intro j p hp e
    let y : Plane := (coord j.1 k.1 p.1,coord j.2 k.2 p.2)
    obtain ⟨u₁,u₂⟩ := Finset.mem_product.mp hi
    obtain ⟨n,hn,d⟩ := A.surjOn (show y ∈
      {p : Plane | p ∈ Icc (-2.5:ℝ) 2.5 ×ˢ Icc (-2.5:ℝ) 2.5 ∧ u.proj (spatial w p.1 p.2) = x}
      from ⟨⟨extent _ u₁ hp.1,extent _ u₂ hp.2⟩,e⟩)
    have q := z.lifts.sheets t n hn
    have eq : z.pairPt t n = y := d
    obtain ⟨ai,si,ui⟩ := decode (z.lifts.cell _ q.1).2 hp.1
      (show coord (z.sector t n).1 (z.lifts.index (z.lifts.first t n)) (z.position t n).1 =
        coord j.1 k.1 p.1 from congrArg Prod.fst eq)
    obtain ⟨aj,sj,uj⟩ := decode (z.lifts.cell _ q.2).2 hp.2
      (show coord (z.sector t n).2 (z.lifts.index (z.lifts.second t n)) (z.position t n).2 =
        coord j.2 k.2 p.2 from congrArg Prod.snd eq)
    exact ⟨n,hn,Prod.ext ai aj,Prod.ext si sj,Prod.ext ui uj⟩

#print axioms panel_sum
end Marks

end Patches
end
end Klein.Spline.Deck
