import GeoProper
import GeoTransport
import GeoTransportReference
import Mathlib.Analysis.Convex.Topology

/-! A single product trivialization over the parameter disk.

Ehresmann's theorem on a contractible base supplies the product
trivialization of the compact family. Only its restriction to the
affine chart and the real segment is needed to evaluate the loops.
All homology readings now take place in a single fixed fiber.
The initial cycle coordinates are recovered from the two monic forms. -/
namespace Bolza.Geo
open PC PeriodHodge PC.MarkedCycles Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

abbrev ParamDisk := Metric.ball (0:ℂ) 2

def segment (u : unitInterval) : ParamDisk :=
  ⟨((u:ℝ):ℂ), by
    rw [ParamDisk,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
    exact u.property.2.trans_lt one_lt_two⟩

theorem segment_continuous : Continuous segment :=
  (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

theorem disk_proper {a : Parameters} {T : Type} [TopologicalSpace T]
    (c : a.Cover (fun z : ParamDisk => (z:ℂ)) T) : IsProperMap c.π := by
  letI : LocallyCompactSpace ParamDisk := (show IsOpen ParamDisk from Metric.isOpen_ball).locallyCompactSpace
  exact c.proper continuous_subtype_val

/-- A product chart of the compact family together with the homology
coordinates of loops in its model fiber. -/
structure ProductFrame (a : Parameters) where
  T : Type
  [totalSpace : TopologicalSpace T]
  F : Type
  [fiberSpace : TopologicalSpace F]
  cover : a.Cover (fun z : ParamDisk => (z:ℂ)) T
  trivialize : T ≃ₜ (ParamDisk × F)
  over : ∀ q, (trivialize q).1 = cover.π q
  read : (unitInterval → F) → Lattice
  free : ∀ H : unitInterval → unitInterval → F, Continuous (Function.uncurry H) →
    (∀ s, H s 1 = H s 0) → read (H 0) = read (H 1)

attribute [instance] ProductFrame.totalSpace ProductFrame.fiberSpace

namespace ProductFrame
variable {a : Parameters} (d : ProductFrame a)

theorem compact : CompactSpace d.F := by
  let f (x : d.T) := (d.trivialize x).2
  have hf : Continuous f := continuous_snd.comp d.trivialize.continuous
  have h := d.cover.compact_preimage continuous_subtype_val
    (isCompact_singleton (x := segment 0))
  have e : f '' (d.cover.π ⁻¹' {segment 0}) = univ := by
    refine eq_univ_iff_forall.mpr fun y => ⟨d.trivialize.symm (segment 0,y),?_,?_⟩
    · rw [mem_preimage,mem_singleton_iff,← d.over,Homeomorph.apply_symm_apply]
    · simp only [f,Homeomorph.apply_symm_apply]
  exact ⟨e ▸ h.image hf⟩

def affine (q : unitInterval × ℂ × ℂ) : d.F :=
  (d.trivialize (d.cover.affine (segment q.1,q.2))).2

theorem over_segment (q : unitInterval × ℂ × ℂ) (h : a.affineFiber q.1 q.2) :
    d.trivialize (d.cover.affine (segment q.1,q.2)) = (segment q.1,d.affine q) :=
  Prod.ext ((d.over _).trans (d.cover.affine_proj _ h)) rfl

theorem affine_continuous :
    ContinuousOn d.affine {q : unitInterval × ℂ × ℂ | a.affineFiber q.1 q.2} := by
  have h : Continuous (fun q : unitInterval × ℂ × ℂ => (segment q.1,q.2)) :=
    (segment_continuous.comp continuous_fst).prodMk continuous_snd
  exact (continuous_snd.comp d.trivialize.continuous).comp_continuousOn
    (d.cover.affine_cont.comp h.continuousOn (fun _ hq => hq))

def coords (u : unitInterval) (c : unitInterval → ℂ × ℂ) : Lattice :=
  d.read (fun t => d.affine (u,c t))

def chart (u : unitInterval) : Chart a.affineFiber d.coords u where
  U := univ
  around := mem_univ _
  isOpen := isOpen_univ
  connected := by
    letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨0,unitInterval.zero_mem⟩)
    exact isPathConnected_univ
  F := d.F
  project := d.affine
  cont := d.affine_continuous.mono fun _ h => h.2
  read := d.read
  free := d.free
  marked := fun _ _ _ _ _ _ => rfl

end ProductFrame

variable {S X : Type}

/-- The two endpoint comparisons use the same integral coordinates.
At the reference end the raw forms are the two monic differentials.
At the other end, the intrinsic Hodge class is expressed in the fixed
basis by complexifying the cohomological marking. -/
structure ProductChart (atlas : Atlas S X) (s : S) (a : Parameters) (r : Reference) where
  frame : ProductFrame a
  start : ∀ c : Cycle, ∀ j : Fin 2,
    (∑ k : Fin 4, (frame.coords 0 (param c.x c.y) k : ℂ) * r.raw j k) = c.period j.val 0
  form : (ℂ → ℂ) → Ambient
  hodge : ∀ f, a.RegularForm f → form f ∈ (atlas.cohom (atlas.forget s)).hol
  integrate : ∀ f, a.RegularForm f → ∀ x y, RegularLoop (a.poly 1) x y →
    (∑ k : Fin 4, (frame.coords 1 (param x y) k : ℂ) *
      Change.complexify (atlas.mark s) (form f) k) =
      ∫ t in Ioc (0:ℝ) 1, deriv x t * f (x t) / y t

namespace ProductChart
variable {atlas : Atlas S X} {s : S} {a : Parameters} {r : Reference}
    (d : ProductChart atlas s a r)

theorem initial : (fun i => d.frame.coords 0 (param (circles i).x (circles i).y)) = r.γ :=
  r.cycles_unique _ (fun j i => d.start (circles i) j)

def endpoint : DeRham (a.poly 1) a.RegularForm (atlas.cohom (atlas.forget s)).hol where
  cycle c := transpose (atlas.mark s) (d.frame.coords 1 c)
  form := d.form
  hodge := d.hodge
  integrate f hf x y h := (dual _ _ _).symm.trans (d.integrate f hf x y h)

def transport : Fixed.Transport atlas s a r.γ where
  mark := d.frame.coords
  charts u := ⟨d.frame.chart u⟩
  initial i := congrFun d.initial i
  finalFiber := d.endpoint
  terminal := fun _ _ _ _ => rfl

include d in
theorem carries (e : atlas.reference = r.marking) :
    Fixed.Carries a (atlas.periods s) :=
  d.transport.carries (fun v i => by rw [e]; exact congrFun (r.compare v) i)

#print axioms disk_proper
#print axioms ProductFrame.compact
#print axioms ProductFrame.over_segment
#print axioms ProductFrame.chart
#print axioms initial
#print axioms transport
#print axioms carries
end ProductChart
end
end Bolza.Geo
