import NTArclength
/-! Ordered finite subdivisions of the mirror components. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery

structure Route {g : ℝ} (a : Collar g) (f : ℕ → Solution a) (D : Readout) where
  count : ℕ
  edge : ℕ → ℕ
  nodup : Set.InjOn edge ↑(range count)
  t : ℕ → ℝ
  first : t 0 = 0
  last : t count = a.L
  mono : ∀ n < count, t n < t (n+1)
  pieces : ∀ n < count, Segment a f D (edge n) (t n) (t (n+1))

structure Mirrors (g : ℝ) (D : Readout) where
  count : ℕ
  collar : Fin count → Collar g
  sectionAt : ∀ k, ℕ → Solution (collar k)
  route : ∀ k, Route (collar k) (sectionAt k) D
  cover : ∀ b, b ∈ bank ↔ ∃ k, ∃ n < (route k).count, (route k).edge n = b
  unique : ∀ k h, ∀ n < (route k).count, ∀ m < (route h).count,
    (route k).edge n = (route h).edge m → k = h

namespace Mirrors
variable {g : ℝ} {D : Readout} (m : Mirrors g D)

def pieces (k : Fin m.count) := (range (m.route k).count).image (m.route k).edge

theorem partition (k : Fin m.count) (n : ℕ) (hn : n < (m.route k).count) :
    (m.route k).edge n ∈ range 36 :=
  Gallery.partition ((m.cover _).mpr ⟨k,n,hn,rfl⟩)

theorem split (F : ℕ → ℂ) :
    (∑ k, ∑ b ∈ m.pieces k, F b) = ∑ b ∈ bank, F b := by
  have u : univ.biUnion m.pieces = bank := by
    ext b
    simp only [mem_biUnion,mem_univ,true_and,pieces,mem_image,mem_range,m.cover]
  rw [← u]
  symm
  apply sum_biUnion
  intro k _ h _ ne
  apply disjoint_left.mpr
  intro b hb hb'
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
  obtain ⟨r,hr,e⟩ := mem_image.mp hb'
  exact ne (m.unique k h n (mem_range.mp hn) r (mem_range.mp hr) e.symm)

theorem period (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) (k : Fin m.count) :
    ((m.sectionAt k i).flow (m.sectionAt k j).dual).period 0 =
    ∑ b ∈ m.pieces k, contribution D i j b := by
  let r := m.route k
  let p := fun t => ((m.sectionAt k i).flow (m.sectionAt k j).dual).P t 0
  have h : Continuous p := Segment.regular (f:=m.sectionAt k) i j
  have t := intervalIntegral.sum_integral_adjacent_intervals
    (a:=r.t) (n:=r.count) (f:=p) (μ:=volume) (fun _ _ => h.intervalIntegrable _ _)
  rw [r.first,r.last] at t
  rw [pieces,sum_image r.nodup]
  refine t.symm.trans (sum_congr rfl fun n hn => ?_)
  exact (r.pieces n (mem_range.mp hn)).integral (m.partition k n (mem_range.mp hn)) i j hi hj

#print axioms period
#print axioms split
end Mirrors
end Glass
end
end Klein.Stability

