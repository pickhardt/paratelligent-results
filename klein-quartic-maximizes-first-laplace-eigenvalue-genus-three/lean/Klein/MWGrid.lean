import MWBins

/-! Counting by the actual fibres of a covering projection.
Finitely many compact rectangles suffice, even on their boundaries.
Only the integral discards the seams. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

variable {X K I : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}
  [Fintype I] [DecidableEq K]

structure Grid (ell : ℝ) (K I : Type) [Fintype I] [DecidableEq K] where
  domain : Set Plane
  chart : Plane → Plane
  cells : Finset K
  tag : Plane → K
  side : Plane → I
  pt : Plane → Plane
  unpack : K → I → Plane → Plane
  patch : ∀ k ∈ cells, I → Patch ell
  price : ∀ k hk j p, (patch k hk j).φ p = chart (unpack k j p)
  valid : ∀ p ∈ domain, tag p ∈ cells ∧ pt p ∈ Q ∧ unpack (tag p) (side p) (pt p) = p
  read : ∀ k ∈ cells, ∀ j, ∀ p ∈ inside, let y := unpack k j p
         y ∈ domain ∧ tag y = k ∧ side y = j ∧ pt y = p

namespace Grid
variable (g : Grid ell K I) (u : Projection μ ell)
def fibre (x : X) := {p | p ∈ g.domain ∧ u.proj (g.chart p) = x}

theorem located {x : X} {p : Plane} (h : p ∈ g.fibre u x) {k : K} (hk : k ∈ g.cells)
    (e : g.tag p = k) : (g.patch k hk (g.side p)).f u (g.pt p) = x := by
  subst k
  change u.proj ((g.patch _ hk _).φ _) = _
  rw [g.price,(g.valid p h.1).2.2]
  exact h.2

theorem unique {x : X} {p q : Plane} (a : p ∈ g.fibre u x) (b : q ∈ g.fibre u x)
    (e : g.tag p = g.tag q) (s : g.side p = g.side q) : p = q := by
  have h := g.valid p a.1
  have k := g.valid q b.1
  have v := g.located u a k.1 e
  rw [s] at v
  have r := (g.patch _ k.1 _).inj u h.2.1 k.2.1 (v.trans (g.located u b k.1 rfl).symm)
  rw [e,s,r,k.2.2] at h
  exact h.2.2.symm

theorem finite (x : X) : (g.fibre u x).Finite := by
  let f := fun p : Plane => (g.tag p,g.side p)
  have z : (f '' g.fibre u x).Finite := by
    apply (g.cells.finite_toSet.prod (finite_univ : (Set.univ : Set I).Finite)).subset
    rintro _ ⟨p,h,rfl⟩
    exact ⟨(g.valid p h.1).1, Set.mem_univ _⟩
  exact z.of_finite_image (fun _ a _ b e => g.unique u a b (congrArg Prod.fst e) (congrArg Prod.snd e))

def points (x : X) := (g.finite u x).toFinset
theorem mem {x : X} {p : Plane} :
    p ∈ g.points u x ↔ p ∈ g.domain ∧ u.proj (g.chart p) = x := Set.Finite.mem_toFinset _

def piece (k : K) (h : Plane → ℝ) (x : X) :=
  ∑ y ∈ g.points u x, if g.tag y = k then h (g.pt y) else 0

theorem price_sum_eq (k : K) (hk : k ∈ g.cells) (h : Plane → ℝ) :
    ∀ᵐ x ∂μ, g.piece u k h x = ∑ j, (g.patch k hk j).push u h x := by
  classical
  let B := g.patch k hk
  filter_upwards [ae_all_iff.mpr (fun j => (B j).regular u)] with x reg
  let T := (Finset.univ : Finset I).filter fun j => x ∈ (B j).region u
  have t : (∑ j, (B j).push u h x) = ∑ j ∈ T, (B j).push u h x := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro j hj hn
    exact indicator_of_not_mem (fun hx => hn (mem_filter.mpr ⟨hj,hx⟩)) _
  change g.piece u k h x = ∑ j, (B j).push u h x
  rw [piece,t,← sum_filter]
  refine sum_bij (fun n _ => g.side n) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have z := (g.mem u).mp a
    exact mem_filter.mpr ⟨Finset.mem_univ _,g.pt p,(g.valid _ z.1).2.1,g.located u z hk b⟩
  · intro p hp q hq eq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    exact g.unique u ((g.mem u).mp a) ((g.mem u).mp c) (b.trans d.symm) eq
  · intro j hj
    obtain ⟨p,hp,hx⟩ := (mem_filter.mp hj).2
    obtain ⟨a,b,c,_⟩ := g.read k hk j p (reg j p hp hx)
    refine ⟨g.unpack k j p,mem_filter.mpr ⟨(g.mem u).mpr ⟨a,?_⟩,b⟩,c⟩
    rw [← g.price k hk]
    exact hx
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    have z := (g.mem u).mp a
    exact ((B _).push_apply u h (g.valid _ z.1).2.1).symm.trans
      (congrArg ((B (g.side p)).push u h) (g.located u z hk b))

#print axioms finite
#print axioms price_sum_eq
end Grid

end Window
end
end Klein.Spline.Deck.Patches
