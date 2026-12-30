import CPaths
/-! Recover the chain metric from local tile distances and fibers. -/
namespace Klein.Hexagonal
open Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
variable {p : Marking} {Y : Type} [MetricSpace Y]

structure Tiling (p : Marking) (Y : Type) [MetricSpace Y] where
  read : Raw → Y
  onto : Function.Surjective read
  short : ∀ v b x y, dist (read (v,b,x)) (read (v,b,y)) ≤
    chordCost (corners (width p) v) x y
  exactNear : ∀ v b x, ∀ᶠ z in 𝓝 x, chordCost (corners (width p) v) z x ≤
    dist (read (v,b,z)) (read (v,b,x))
  seam : ∀ v b j t, read (v,b,seamPoint j t) = read (v,!b,seamPoint j t)
  cuff : ∀ i b c s t, matchAt (width p i) (shift p i) b c s t →
    read (bank (origin i) b (width p i) s) = read (bank (target i) c (width p i) t)
  fiber : ∀ x y, read x = read y → Chain (net p).leg x y 0

namespace Tiling
variable (a : Tiling p Y)
theorem leg {x y r} (h : (net p).leg x y r) : dist (a.read x) (a.read y) ≤ r := by
  change Leg (width p) (shift p) _ _ _ at h
  cases h with
  | inside => exact a.short _ _ _ _
  | seam => exact dist_le_zero.mpr (a.seam _ _ _ _)
  | stitch i b c s t h => exact dist_le_zero.mpr (a.cuff i b c s t h)

theorem lower (x y : Raw) :
    dist (a.read x) (a.read y) ≤ dist ((net p).point x) ((net p).point y) := by
  refine le_csInf ((net p).connected x y : ((net p).costs x y).Nonempty) ?_
  intro r h
  change Chain (net p).leg x y r at h
  induction h with
  | stay => exact (dist_self _).le
  | one t => exact a.leg t
  | back _ b => rw [dist_comm]; exact b
  | join _ _ b c => exact (dist_triangle _ _ _).trans (add_le_add b c)

def back (y : Y) := (net p).point (Classical.choose (a.onto y))

theorem cancel (x : Raw) : a.back (a.read x) = (net p).point x :=
  dist_le_zero.mp ((net p).le (a.fiber _ _ (Classical.choose_spec (a.onto (a.read x)))))

theorem fixed (v : Fin 4) (b : Bool) (x : Hull) :
    ∀ᶠ z : Raw in 𝓝 (v,b,x), z.1 = v ∧ z.2.1 = b := by
  have h (i : Fin 4) : ∀ᶠ t in 𝓝 i, t = i := (isOpen_discrete {i}).mem_nhds (mem_singleton i)
  have q (i : Bool) : ∀ᶠ t in 𝓝 i, t = i := (isOpen_discrete {i}).mem_nhds (mem_singleton i)
  have l : Tendsto (fun z : Raw => z.1) (𝓝 (v,b,x)) (𝓝 v) := continuous_fst.continuousAt
  have r : Tendsto (fun z : Raw => z.2.1) (𝓝 (v,b,x)) (𝓝 b) :=
    (continuous_fst.comp continuous_snd).continuousAt
  exact (l.eventually (h v)).and (r.eventually (q b))

theorem raw_cont : Continuous a.read := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨v,b,x⟩
  have k : Tendsto (fun z : Raw => z.2.2) (𝓝 (v,b,x)) (𝓝 x) :=
    (continuous_snd.comp continuous_snd).continuousAt
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := tendsto_iff_dist_tendsto_zero.mp ((place_cont p v b).continuousAt.tendsto.comp k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [fixed v b x] with z hz
  obtain ⟨i,j,s⟩ := z
  obtain ⟨rfl,rfl⟩ := (show i = v ∧ j = b from hz)
  exact a.lower _ _

theorem local_back : LocallyShort a.back := by
  refine via_compact a.raw_cont a.onto ?_
  rintro ⟨v,b,x⟩
  have k : Tendsto (fun z : Raw => z.2.2) (𝓝 (v,b,x)) (𝓝 x) :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [fixed v b x,k.eventually (a.exactNear v b x)] with z hz d
  rw [a.cancel,a.cancel]
  obtain ⟨i,j,s⟩ := z
  obtain ⟨rfl,rfl⟩ := (show i = v ∧ j = b from hz)
  exact ((net p).realized (.inside ..)).trans d

def equivalence (g : Segments Y) : Y ≃ᵢ Glued p := by
  have h : Isometry a.back := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨s,rfl⟩ := a.onto x
    obtain ⟨t,rfl⟩ := a.onto y
    refine le_antisymm (a.local_back.bound g _ _) ?_
    rw [a.cancel,a.cancel]
    exact a.lower _ _
  have u : Function.Surjective a.back := by
    intro x
    refine Quotient.inductionOn x ?_
    intro s
    exact ⟨a.read s,a.cancel s⟩
  exact ⟨Equiv.ofBijective a.back ⟨h.injective,u⟩,h⟩

#print axioms equivalence
end Tiling
end
end Klein.Hexagonal
