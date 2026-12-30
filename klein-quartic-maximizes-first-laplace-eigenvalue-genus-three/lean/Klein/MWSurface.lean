import MWMarking
/-! Local surface laws suffice for the three-curve inequality.
All the summations and all choices of signs are internal. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted Klein.Pf.Homology Darts
variable {l : ℕ → ℝ} {lam : ℝ}
variable {u : Cycles l} {Y : Catalog u} {S : Y.Surface} {i j k : ℕ}

variable {torus : ℕ → ℕ → ℕ → Prop} {q : Primitive.SurfaceData lam l torus}

structure Data (q : Primitive.SurfaceData lam l torus) where
  area : @Volume l q.cycles.toCover q.area.measurable q.area.μ
  center : Recenter q.cycles.toFamily
  pairing : Pairing (C:=q.cycles.toFamily) q.area
  green : letI := q.area.measurable
          ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
          Green q.area pairing (C:=q.cycles.toFamily) ⟨sys,sorted,area,center⟩
  marking : ∀ S, q.domains.genus S = 1 → q.domains.holes S = 1 →
    Nonempty (Marking q.domains S)

theorem Data.lower (v : Data q) (high : G ≤ lam) (sys : ∀ i, 3.92932 < l i)
    (sorted : Monotone l) (last : l 18 < 4.19)
    (ij : i < j) (jk : j < k) (rk : k < 19) (tor : torus i j k)
    (hi : l i/2 ∈ box) (hj : l j/2 ∈ box) (hk : l k/2 ∈ box) :
    12.27 < l i + l j + l k := by
  letI := q.area.measurable
  rw [← q.supported] at tor
  obtain ⟨S,g,b,ci,cj,ck⟩ := tor
  obtain ⟨m⟩ := v.marking S g b
  have gap : 2.617 ≤ lam := le_trans (by norm_num [G] : (2.617:ℝ) ≤ G) high
  obtain ⟨w⟩ := m.triangle q.geodesics.division ⟨sys,sorted,last⟩ gap ij jk rk ci cj ck
  exact w.lower v.pairing _ (v.green sys sorted) high ij jk hi hj hk
#print axioms Data.lower

end Window
end
end Klein.Spline.Deck.Patches
