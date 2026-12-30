import NGradient
import NHandle
import NEigen
import NQuartic

/-! # A competitor given by its group
The covering plane, area, Dirichlet form, spectral gap, integration by parts and
deck group of a competitor are those of the quotient of the hyperbolic plane by
a discrete group. What remains to be cited is listed in `Facts`. -/
namespace Klein.Fuchs
open MeasureTheory Set
open Primitive.Lifted Pants.Weave.Paving
open Stability CellComparison
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

/-- Normal coordinates around a system of `n` disjoint geodesics of total length
`b` with two sides: the distance `r` to the system, the pieces with their area by
Gauss and Bonnet, and the normal rays up to distance `0.9`. The distance has unit
gradient. -/
structure Normals (l : ℕ → ℝ) (h : GenusThree S) (G : Geodesics S l) (n : ℕ) (b : ℝ) where
  r : S.Point → ℝ
  nonneg : ∀ x, 0 ≤ r x
  measurable : Measurable r
  side : S.Point → Bool
  split : ∀ c, MeasurableSet {x | side x = c}
  genus : Bool → ℕ
  count : Bool → ℕ
  gb : ∀ c, (h.area G.loops).real {x | side x = c} = 2*Real.pi*((n:ℝ)+2*((genus c:ℝ)-count c))
  size : ∀ c, 0 < (h.area G.loops).real {x | side x = c}
  single : n = 1 → ∀ c, count c = 1
  markings : n = 1 → ∀ c, genus c = 1 → Nonempty (Short.PrimitivePairs l b)
  rays : Bool → Primitive.Lifted.Rays b
  point : Bool → ℝ × ℝ → S.Point
  proj : ∀ c, Measurable (point c)
  area : ∀ c, Measure.map (point c) (rays c).area = (h.area G.loops).restrict {x | side x = c ∧ r x ≤ 0.9}
  radial : ∀ c, ∀ᵐ p ∂(rays c).area, r (point c p) = p.1
  domain : ∀ c, Tame S (mask r side c)
  unit : ∀ c, ∀ᵐ x ∂h.area G.loops, side x = c → 0 < r x → r x < 0.9 → energyDensity S (mask r side c) x = 1

def Normals.map {h : GenusThree S} {n : ℕ} {b : ℝ} (N : Normals l h G n b) : NormalMap l (h.weak G.loops) (h.area G.loops) n b :=
  ⟨N.r,N.nonneg,N.measurable,N.side,N.split,N.genus,N.count,N.gb,N.size,N.single,N.markings,N.rays,N.point,N.proj,N.area,
    N.radial,localForm G.loops h.toClosed,N.domain,N.unit⟩

/-- The surface cut along a system of disjoint simple closed geodesics. -/
structure CutSurface (h : GenusThree S) (H : Homology G) (c : Primitive.L) where
  parts : Complement H.cycles.v id c
  patches : Patches (H.topology h.discrete).plane parts
  potentials : Potentials patches
  normal : c ≠ [] → (∃ f : ℕ → Bool, ∀ i ∈ c, f (banks parts i false) ≠ f (banks parts i true)) →
    Normals l h G c.length (c.map l).sum

def CutSurface.banks {h : GenusThree S} {H : Homology G} {c : Primitive.L} (C : CutSurface h H c) :
    Banks (H.topology h.discrete) (h.areaForm G.loops) c :=
  ⟨C.parts,C.patches,C.potentials,fun n f => (C.normal n f).map⟩

/-- The frames, topology and area of the surface, with the cut surfaces of its
systems of disjoint geodesics (classification of surfaces). -/
def planeOf (h : GenusThree S) (H : Homology G)
    (cut : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutSurface h H c)) :
    Plane (h.first G.loops) l where
  cycles := H.cycles
  form := h.weak G.loops
  area := h.areaForm G.loops
  deck := H.deck
  anchor := H.anchor
  frames := H.frames
  top := H.topology h.discrete
  cut c n e := (cut c n e).some.banks

variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X}

/-- The facts cited for the quotient surface. The first two are the Selberg trace
formula and the crossing equations, the next three describe the pieces of the
surface cut along geodesics and its one-holed tori, and the last contains the four marking facts. -/
structure Facts (atlas : Pants.Atlas M K model) (x : X) (h : GenusThree S) (H : Homology G) where
  lam : ℕ → ℝ
  first : lam 0 = h.first G.loops
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  cut : ∀ c : Primitive.L, c.Nodup → H.cycles.embedded c → Nonempty (CutSurface h H c)
  regions : Regions (planeOf h H cut)
  torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
    Nonempty (TorusGroup H regions.curves.domains U)
  textbook : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Klein.Free regions.curves.domains.supports →
    Textbook atlas x regions.curves

/-- Competitor data over a spectral gap that is known to be the eigenvalue. -/
def assemble {atlas : Pants.Atlas M K model} (r : ℝ) (e : r = eig x) (lam : ℕ → ℝ) (first : lam 0 = r)
    (ordered : Monotone lam) (sorted : Monotone l) (crossing : KMP.Data lam) (selberg : StandardTrace lam l)
    (plane : Plane r l) (regions : Regions plane)
    (area : letI := plane.area.measurable; plane.anchor.AreaLaw plane.area.μ)
    (pair : Spline.Deck.Patches.Window.Pairing (C := plane.cycles.toFamily) plane.area)
    (limits : letI := plane.area.measurable
      ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
        Spline.Deck.Patches.Window.Pullback pair (C := plane.cycles.toFamily) ⟨sys,sorted,plane.frames.volume area,plane.frames.recenter⟩)
    (torus : ∀ U, regions.curves.domains.genus U = 1 → regions.curves.domains.holes U = 1 →
      Nonempty (Spline.Deck.Patches.Window.TorusData regions.curves.domains U))
    (textbook : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Klein.Free regions.curves.domains.supports →
      Textbook atlas x regions.curves) : CompetitorData atlas eig x := by
  subst e
  exact ⟨lam,first,l,ordered,sorted,crossing,selberg,plane,regions,area,pair,limits,torus,textbook⟩

theorem assemble_length {atlas : Pants.Atlas M K model} (r : ℝ) (e : r = eig x) (lam : ℕ → ℝ) (first ordered sorted crossing selberg)
    (plane : Plane r l) (regions area pair limits torus textbook) :
    (assemble (atlas := atlas) (eig := eig) (x := x) (l := l) r e lam first ordered sorted crossing selberg plane regions
      area pair limits torus textbook).l = l := by
  subst e; rfl

/-- The complete competitor data: the area law, the pairing and the integration
by parts are theorems about the quotient. -/
def Facts.data {atlas : Pants.Atlas M K model} {h : GenusThree S} {H : Homology G} (F : Facts atlas x h H)
    (pairs : NielsenPairs) (inner : NielsenInner) (e : h.first G.loops = eig x) : CompetitorData atlas eig x :=
  assemble (h.first G.loops) e F.lam F.first F.ordered F.sorted F.crossing F.selberg (planeOf h H F.cut) F.regions
    (h.area_law H) (h.pairing H) (fun sys sorted => pullback G h H ⟨sys,sorted,H.frames.volume (h.area_law H),H.frames.recenter⟩) (fun U g c => (F.torus U g c).map fun T => T.data pairs inner) F.textbook

theorem Facts.data_length {atlas : Pants.Atlas M K model} {h : GenusThree S} {H : Homology G} (F : Facts atlas x h H)
    (pairs : NielsenPairs) (inner : NielsenInner) (e : h.first G.loops = eig x) : (F.data pairs inner e).l = l := by
  exact assemble_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms Facts.data
end
end Klein.Fuchs

namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison Fuchs
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000

/-- A competitor given by a Fuchsian group: a marked glued surface isometric to
it, its uniformization by the group, the closed geodesics, Poincaré duality,
the cited facts and the volume bounds. -/
def GroupAt (P : Chart Parameter) (Y : Type) [MetricSpace Y] : Prop :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p) (S : SurfaceGroup) (_ : Uniform Y S) (l : ℕ → ℝ) (G : Geodesics S l) (h : GenusThree S)
    (H : Homology G) (_ : Facts P.atlas (forget p) h H), Nonempty (Tubes.Sakurai Y (l 0))

theorem GroupAt.competitor {P : Chart Parameter} {Y : Type} [MetricSpace Y] (pairs : NielsenPairs) (inner : NielsenInner)
    (w : GroupAt P Y) : CompetitorAt P Y := by
  obtain ⟨p,i,S,u,l,G,h,H,F,b⟩ := w
  have e : h.first G.loops = objective (forget p) := (u.first_eq h.toClosed G).symm.trans (first_eq i)
  exact ⟨p,i,F.data pairs inner e,by rwa [F.data_length pairs inner e]⟩

/-- The maximum theorem with competitors given by their groups. `pairs` and `inner`
are two theorems of Nielsen on the free group of rank two. -/
theorem QuarticModel.group_maximum {a : Surface (Glued reference)} (k : QuarticModel a)
    (localLaw : k.model.quartic.Realized) (pairs : NielsenPairs) (inner : NielsenInner) {Y : Type} [MetricSpace Y] [CompactSpace Y] (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → GroupAt k.model.quartic.chart Y) :
    d.eigenvalue ≤ a.eigenvalue ∧
      (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ Glued reference)) :=
  k.maximum localLaw d fun h => (w h).competitor pairs inner

#print axioms QuarticModel.group_maximum
end
end Klein.Hexagonal.Poisson
