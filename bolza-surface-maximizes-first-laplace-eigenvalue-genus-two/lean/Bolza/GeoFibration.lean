import GeoEhresmann

/-! A uniform two-chart formulation of the geometric theorem.

In each chart the source is an open piece of a regular level set
y² = p(z,x). The map (z,x,y) ↦ (z,y²-p(z,x)) is submersive there.
The implicit function theorem makes the source a smooth manifold
and its projection to z a submersion. Smooth ambient extensions of
both coordinate changes guarantee compatibility. A proper surjective
submersion is a smooth fiber bundle by Ehresmann's theorem, and a
bundle over a convex open subset of ℂ is trivial.

The sole fibration principle below is quantified over both equations
and the entire topological family. We verify the chart changes for
the moving quintic and recover the preceding transport interface. -/
namespace Bolza.Geo
open PC PC.Parameters PC.MarkedCycles PeriodHodge MeasureTheory Set Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace TwoCharts
abbrev Equation := ℂ → ℂ → ℂ
abbrev Point (D : Set ℂ) := D × ℂ × ℂ
abbrev points (D : Set ℂ) (p : Equation) := locus p (fun z : D => (z:ℂ))

variable {D : Set ℂ} {T : Type} [TopologicalSpace T]

def ambient (w : Point D) : ℂ × ℂ × ℂ := (w.1,w.2)

/-- Coordinate overlap, expressed without differentiable structures on
the submanifolds. A smooth map in the ambient space agrees with the
coordinate change on a relative neighborhood in the source. -/
def Transition (p q : Equation) (A B : Point D → T) : Prop :=
  ∀ u ∈ points D p, ∀ v ∈ points D q, A u = B v →
    ∃ g : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ, ContDiffAt ℂ ⊤ g (ambient u) ∧
      g (ambient u) = ambient v ∧
      ∀ᶠ w in 𝓝 u, w ∈ points D p →
        ∃ t ∈ points D q, A w = B t ∧ g (ambient w) = ambient t

def OpenChart (p : Equation) (A : Point D → T) : Prop :=
  IsOpenEmbedding (fun u : points D p => A u)

/-- The topological atlas and its smooth overlap germs. -/
structure Presentation (π : T → D) (p q : Equation) (A B : Point D → T) : Prop where
  first : OpenChart p A
  second : OpenChart q B
  first_proj : ∀ u ∈ points D p, π (A u) = u.1
  second_proj : ∀ u ∈ points D q, π (B u) = u.1
  cover : ∀ t : T, t ∈ A '' points D p ∪ B '' points D q
  forward : Transition p q A B
  backward : Transition q p B A

structure Product (π : T → D) where
  F : Type
  [fiberSpace : TopologicalSpace F]
  trivialize : T ≃ₜ (D × F)
  over : ∀ t, (trivialize t).1 = π t

end TwoCharts
open TwoCharts

/-- The external fibration principle, independent of the quintic,
the markings, the chosen loops, and the Hodge data. -/
def ClassicalEhresmann : Prop :=
  ∀ (D : Set ℂ) (T : Type) [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    (π : T → D) (p q : Equation) (A B : Point D → T),
    IsOpen D → Convex ℝ D → D.Nonempty →
    Presentation π p q A B → Continuous π → IsProperMap π → Function.Surjective π →
    (ContDiff ℂ ⊤ (equationMap p) ∧ ContDiff ℂ ⊤ (equationMap q)) →
    (∀ z : D, Submersive p z ∧ Submersive q z) →
    Nonempty (TwoCharts.Product π)

namespace TwoCharts
variable {D : Set ℂ} {T : Type} [TopologicalSpace T]

def inversion (w : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (w.1,w.2.1⁻¹,w.2.2/w.2.1^3)

def change (w : Point D) : Point D := (w.1,w.2.1⁻¹,w.2.2/w.2.1^3)

theorem smooth_inversion (u : Point D) (h : u.2.1 ≠ 0) :
    ContDiffAt ℂ ⊤ inversion (ambient u) := by
  have x : ContDiff ℂ ⊤ (fun w : ℂ × ℂ × ℂ => w.2.1) := contDiff_fst.comp contDiff_snd
  have y : ContDiff ℂ ⊤ (fun w : ℂ × ℂ × ℂ => w.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiffAt_fst.prodMk ((x.contDiffAt.inv h).prodMk
    (y.contDiffAt.div (x.pow 3).contDiffAt (pow_ne_zero 3 h)))

theorem transition_of_change {p q : Equation} {A B : Point D → T}
    (hb : OpenChart q B)
    (nonzero : ∀ u ∈ points D p, ∀ v ∈ points D q, A u = B v → u.2.1 ≠ 0)
    (glue : ∀ u ∈ points D p, u.2.1 ≠ 0 → change u ∈ points D q ∧ A u = B (change u)) :
    Transition p q A B := by
  intro u hu v hv eq
  have h := nonzero u hu v hv eq
  obtain ⟨hv',e⟩ := glue u hu h
  have same : change u = v := by
    apply congrArg Subtype.val (show (⟨change u,hv'⟩ : points D q) = ⟨v,hv⟩ from
      hb.injective (e.symm.trans eq))
  refine ⟨inversion,smooth_inversion u h,?_,?_⟩
  · rw [← same]
    rfl
  · have hc : ContinuousAt (fun w : Point D => w.2.1) u :=
      (continuous_fst.comp continuous_snd).continuousAt
    filter_upwards [hc.eventually_ne h] with w hw
    intro hmem
    have z := glue w hmem hw
    exact ⟨change w,z.1,z.2,rfl⟩

end TwoCharts

/-- Topological input for the given curve. The two inclusions have
open images with the subspace topology on each model. The excluded
points in either chart do not belong to the overlap. -/
structure SurfaceFamily (a : Parameters) where
  T : Type
  [totalSpace : TopologicalSpace T]
  [hausdorff : T2Space T]
  [countable : SecondCountableTopology T]
  cover : a.Cover (fun z : ParamDisk => (z:ℂ)) T
  affine : OpenChart a.poly cover.affine
  infinity : OpenChart a.reciprocalFamily cover.infinity
  overlap : ∀ u ∈ points ParamDisk a.poly, ∀ v ∈ points ParamDisk a.reciprocalFamily,
    cover.affine u = cover.infinity v → u.2.1 ≠ 0 ∧ v.2.1 ≠ 0

attribute [instance] SurfaceFamily.totalSpace SurfaceFamily.hausdorff SurfaceFamily.countable

namespace SurfaceFamily
variable {a : Parameters} (d : SurfaceFamily a)

theorem presentation : Presentation d.cover.π a.poly a.reciprocalFamily
    d.cover.affine d.cover.infinity where
  first := d.affine
  second := d.infinity
  first_proj := d.cover.affine_proj
  second_proj := d.cover.infinity_proj
  cover := d.cover.cover
  forward := by
    apply transition_of_change d.infinity
      (fun u hu v hv e => (d.overlap u hu v hv e).1)
    intro u hu h
    exact ⟨a.to_reciprocal u.1 u.2.1 u.2.2 h hu, d.cover.glue u.1 u.2.1 u.2.2 h hu⟩
  backward := by
    apply transition_of_change d.affine
      (fun u hu v hv e => (d.overlap v hv u hu e.symm).2)
    intro u hu h
    exact ⟨a.from_reciprocal u.1 u.2.1 u.2.2 h hu, d.cover.glue_reverse u.1 u.2.1 u.2.2 h hu⟩

def disk (eh : ClassicalEhresmann) : DiskFamily a where
  T := d.T
  cover := d.cover
  ehresmann := by
    intro ho hc hp hs smooth sub
    obtain ⟨t⟩ := eh ParamDisk d.T d.cover.π _ _ _ _ ho hc
      ⟨segment 0,(segment 0).property⟩ d.presentation d.cover.cont hp hs smooth sub
    letI := t.fiberSpace
    exact ⟨⟨t.F,t.trivialize,t.over⟩⟩

#print axioms presentation
#print axioms disk
end SurfaceFamily

namespace SurfaceFamily
variable {a : Parameters} (d : SurfaceFamily a)

/-- Evaluate a loop in the fixed model supplied by a product.
Only the chart at the specified parameter enters this definition. -/
def coords (t : DiskProduct d.cover.π) (read : (unitInterval → t.F) → Lattice)
    (u : unitInterval) (c : unitInterval → ℂ × ℂ) : Lattice :=
  read fun v => (t.trivialize (d.cover.affine (segment u,c v))).2

end SurfaceFamily

variable {S X : Type}

/-- Endpoint integration in a single product of the family. The
homology basis is fixed by the reference fiber, regardless of the
particular product used to identify the fibers. -/
structure FiberComparison (atlas : Atlas S X) (s : S) (a : Parameters) (r : Reference)
    (d : SurfaceFamily a) (t : DiskProduct d.cover.π) where
  read : (unitInterval → t.F) → Lattice
  free : ∀ H : unitInterval → unitInterval → t.F, Continuous (Function.uncurry H) →
    (∀ u, H u 1 = H u 0) → read (H 0) = read (H 1)
  start : ∀ c : Cycle, ∀ j : Fin 2,
    (∑ k : Fin 4, (d.coords t read 0 (param c.x c.y) k : ℂ) * r.raw j k) =
      c.period j.val 0
  form : (ℂ → ℂ) → Ambient
  hodge : ∀ f, a.RegularForm f → form f ∈ (atlas.cohom (atlas.forget s)).hol
  integrate : ∀ f, a.RegularForm f → ∀ x y, RegularLoop (a.poly 1) x y →
    (∑ k : Fin 4, (d.coords t read 1 (param x y) k : ℂ) *
      Change.complexify (atlas.mark s) (form f) k) =
      ∫ t in Ioc (0:ℝ) 1, deriv x t * f (x t) / y t

structure Fibration (atlas : Atlas S X) (s : S) (a : Parameters) (r : Reference) where
  family : SurfaceFamily a
  comparison : ∀ t : DiskProduct family.cover.π, FiberComparison atlas s a r family t

namespace Fibration
variable {atlas : Atlas S X} {s : S} {a : Parameters} {r : Reference}
    (d : Fibration atlas s a r)

def chart (eh : ClassicalEhresmann) : Ehresmann atlas s a r :=
  let c := d.comparison (d.family.disk eh).product
  { family := d.family.disk eh
    read := c.read
    free := c.free
    start := c.start
    form := c.form
    hodge := c.hodge
    integrate := c.integrate }

include d in
theorem carries (eh : ClassicalEhresmann) (e : atlas.reference = r.marking) :
    Fixed.Carries a (atlas.periods s) := (d.chart eh).carries e

#print axioms chart
#print axioms carries
end Fibration
end
end Bolza.Geo
