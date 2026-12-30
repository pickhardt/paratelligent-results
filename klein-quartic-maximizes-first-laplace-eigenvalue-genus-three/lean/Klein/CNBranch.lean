import CNClamp

/-! # Finite distance branches on paths
The hypothesis concerns the multiset of distances, without a fixed
numbering near the point. Every local branch carries its signed distance
through zero, and remains in the formula after passing the outer radius
with identically zero weight. -/
namespace Klein.Sys
open MeasureTheory Real Set Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

open scoped Topology
namespace Fermi
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}
    {a : Chart μ ell} {b : Frame a} {u g : ℝ → ℝ}
    {γ : ℝ → X} {r v w : ℝ}

def radii (a : Chart μ ell) (x : X) : Multiset ℝ :=
  (active a.slots x).val.map (fun i => a.dist (x,i))

def kept {n : ℕ} (s : Finset (Fin n)) (d : Fin n → ℝ → ℝ) (t : ℝ) :=
  s.filter fun i => |d i t| ≤ R

structure Branches (b : Frame a) (γ : ℝ → X) (r v w : ℝ) where
  dist : Fin a.n → ℝ → ℝ
  vel : Fin a.n → ℝ → ℝ
  reg : ∀ i, Continuous (vel i)
  deriv : ∀ i s, HasDerivAt (dist i) (vel i s) s
  base : ∀ i ∈ active a.slots (γ r), dist i r = a.dist (γ r,i)
  first : ∀ i ∈ active a.slots (γ r), vel i r = b.nx (γ r,i) * v + b.ny (γ r,i) * w
  localRadii : ∀ᶠ s in 𝓝 r, radii a (γ s) =
    (kept (active a.slots (γ r)) dist s).val.map (fun i => |dist i s|)

namespace Branches
variable (d : Branches b γ r v w) (h : Profile u g)

def value (d : Branches b γ r v w) (u : ℝ → ℝ) (s : ℝ) :=
  ∑ i ∈ active a.slots (γ r), reflect u (d.dist i s)
def slope (d : Branches b γ r v w) (g : ℝ → ℝ) (s : ℝ) :=
  ∑ i ∈ active a.slots (γ r), signed g (d.dist i s) * d.vel i s

theorem localValue : (a.cover.push u ∘ γ) =ᶠ[𝓝 r] d.value u := by
  filter_upwards [d.localRadii] with s hs
  rw [Function.comp_apply,a.push_eq]
  unfold total
  rw [Finset.sum_eq_multiset_sum]
  have q := congrArg (fun m : Multiset ℝ => (m.map u).sum) hs
  unfold radii at q
  simp only [Multiset.map_map] at q
  refine q.trans ?_
  rw [Finset.sum_map_val,kept,Finset.sum_filter]
  rfl

include h

theorem rate (s : ℝ) : HasDerivAt (d.value u) (d.slope g s) s :=
  HasDerivAt.sum (A:=fun i => reflect u ∘ d.dist i)
    (fun i _ => (h.reflected _).comp s (d.deriv i s))

theorem smooth : Continuous (d.slope g) := by
  apply continuous_finset_sum
  intro i _
  exact (h.sign_cont.comp (continuous_iff_continuousAt.mpr fun s =>
    (d.deriv i s).continuousAt)).mul (d.reg i)

include d in
theorem derivative : HasDerivAt (a.cover.push u ∘ γ)
    (b.dx g (γ r) * v + b.dy g (γ r) * w) r := by
  have q : d.slope g r = b.dx g (γ r) * v + b.dy g (γ r) * w := by
    unfold Frame.dx Frame.dy total slope
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [d.first i hi,d.base i hi,h.sign_eq (a.small _)]
    ring
  rw [← q]
  exact (d.rate h r).congr_of_eventuallyEq d.localValue

include d in
theorem smoothAt {D : ℝ → ℝ}
    (j : ∀ s, HasDerivAt (a.cover.push u ∘ γ) (D s) s) : ContinuousAt D r := by
  apply (d.smooth h).continuousAt.congr
  filter_upwards [(d.localValue (u:=u)).eventuallyEq_nhds] with s hs
  exact ((d.rate h s).congr_of_eventuallyEq hs).unique (j s)

end Branches
end Fermi
end
end Klein.Sys
