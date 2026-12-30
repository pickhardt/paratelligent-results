import NOutline
import NReduced
import NCrossing

/-! # Neighbourhoods of three curves and the final comparison
`Kernel` describes a neighbourhood of three curves that cross pairwise once, with its
contractible complementary regions filled in: a surface of genus one with at most three
boundary curves in a surface of genus three. The comparison is assembled from it. -/
namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
open Stability Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 46000

variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface} {a : Anchored D}

/-- A neighbourhood of three curves that cross pairwise once, with its contractible
complementary regions filled in. It has genus one, and its boundary curves are the
essential boundary circuits `q.cuffs a`.

* `outside`, `flags`, `total`: the complement is a union of surfaces with genus and
  boundary, whose Euler characteristics add up to that of a surface of genus three.
* `apart`: the neighbourhood does not have exactly two boundary curves that are
  isotopic, since they would bound an annulus and the surface would have genus two.
* `disjoint`: the geodesics isotopic to different boundary curves are disjoint. -/
structure Kernel (a : Anchored D) (q : Triple C) where
  region : Set C.Point
  carries : ∀ u ∈ [q.i,q.j,q.k], ∀ t, C.path u t ∈ region
  outside : List SideRegion
  flags : ((outside.map SideRegion.cuffs).flatten).Perm (q.cuffs a)
  total : 2+(q.cuffs a).length+(outside.map SideRegion.cost).sum = 6
  apart : ∀ u, q.cuffs a ≠ [u,u]
  disjoint : ∀ u ∈ q.cuffs a, ∀ w ∈ q.cuffs a, u ≠ w → C.surface.meet u w = 0

namespace Kernel

/-- The neighbourhoods as a list of subsurfaces. -/
def catalog (u : ∀ q : Triple C, Kernel a q) : Catalog C where
  Surface := Triple C
  inside q := (u q).region
  genus _ := 1
  holes q := (q.cuffs a).length

variable (u : ∀ q : Triple C, Kernel a q)

def neighborhood (q : Triple C) : Neighborhood (catalog u) q.m (q.labels a) where
  S := q
  inside x t _ := by
    refine (u q).carries _ ?_ _
    unfold Marks.carrier; split_ifs <;> simp
  parts :=
    { boundary := rfl
      cells := (u q).outside
      flags := (u q).flags
      add := (u q).total
      parallel := fun v _ e => absurd e ((u q).apart v)
      minimal := (u q).disjoint }
  extra _ := 0
  euler := by
    have h : (q.cuffs a).length+caps (q.labels a) = 3 := q.count a
    have c : Fintype.card Arc = 6 := by decide
    change 2*1+(q.cuffs a).length+caps (q.labels a)+3+_ = 2+_
    simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,Finset.card_univ,c,smul_eq_mul,mul_one]
    omega

theorem triple_simple (q : Triple C) (t : Fin 3) : C.surface.simple (car q.m t) := by
  fin_cases t
  · exact q.si
  · exact q.sj
  · exact q.sk

def boundaries (J : Frames a) (o : ∀ q : Triple C, Outline a q.m) (q : Triple C) : Boundaries (catalog u) a.sheets q.m where
  small := a.small q.m
  large := a.large q.m
  triangle := (o q).triangle J (triple_simple q)
  hexagon := (o q).hexagon J (triple_simple q)
  region := neighborhood u q

/-- The curves on the surface with their neighbourhoods. -/
def curves {lam : ℝ} (p : Plane lam l) (u : ∀ q : Triple p.cycles, Kernel p.anchor q)
    (o : ∀ q : Triple p.cycles, Outline p.anchor q.m) : CurveComparison.Curves lam l where
  cycles := p.cycles
  form := p.form
  area := p.area
  deck := p.deck
  anchor := p.anchor
  frames := p.frames
  top := p.top
  cut := p.cut
  domains := catalog u
  borders i hi j hj k hk si sj sk m := ⟨boundaries u p.frames o ⟨i,j,k,hi,hj,hk,si,sj,sk,m⟩⟩

end Kernel

/-! ### The comparison from the curves -/
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

/-- The data of a competitor with spectral gap `r`. -/
structure CurveData (atlas : Pants.Atlas M K model) (x : X) (r : ℝ) (l : ℕ → ℝ) where
  lam : ℕ → ℝ
  first : lam 0 = r
  ordered : Monotone lam
  sorted : Monotone l
  crossing : HermitianCrossing lam
  selberg : StandardTrace lam l
  curves : CurveComparison.Curves r l
  area : letI := curves.area.measurable; curves.anchor.AreaLaw curves.area.μ
  pair : Pairing (C:=curves.cycles.toFamily) curves.area
  limits : letI := curves.area.measurable
           ∀ (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l),
           Pullback pair (C:=curves.cycles.toFamily) ⟨sys,sorted,curves.frames.volume area,curves.frames.recenter⟩
  torus : ∀ U, curves.domains.genus U = 1 → curves.domains.holes U = 1 → Nonempty (TorusData curves.domains U)
  textbook : (∀ i, 3.92932 < l i) → l 18 < 4.19 → Klein.Free curves.domains.supports → Textbook atlas x curves

/-- The marked surface is recovered from the curves, as in `CurveData`. -/
theorem CurveData.recover {r : ℝ} (c : CurveData atlas x r l) (mirror : Pants.MirrorLaw atlas)
    (sys : 3.92932 < l 0) (high : G ≤ r) :
    (∀ i, 3.92932 < l i) ∧ Monotone l ∧ l 18 < 4.19 ∧
    ∃ b : MetricCase X M E K x l, ∀ h, ‖h‖ ≤ 0.065 → b.forget (b.P h) = model h := by
  have h : G ≤ c.lam 0 := c.first.symm ▸ high
  have lower (i : ℕ) : 3.92932 < l i := sys.trans_le (c.sorted (Nat.zero_le i))
  let rows := rows_of_crossing c.ordered c.sorted c.crossing c.selberg lower h
  obtain ⟨_, _, w, _⟩ := orderStatistics rows
  have short (i : ℕ) (hi : i < 19) : l i < 4.19 := lt_of_le_of_lt (c.sorted (show i ≤ 18 by omega)) w
  have box (i : ℕ) (hi : i < 19) : l i / 2 ∈ Torus.box := by
    constructor <;> linarith only [lower i, short i hi]
  let windows : Data c.curves.surface := by
    letI := c.curves.area.measurable
    exact fromRestrictions (q := c.curves.surface) (c.curves.frames.volume c.area) c.curves.frames.recenter
      c.pair c.limits (fun U g h => (c.torus U g h).map TorusData.marking)
  have free : Klein.Free c.curves.domains.supports := by
    intro i j k ij jk hk tor
    have bound := windows.lower high lower c.sorted w ij jk hk tor (box i (by omega)) (box j (by omega)) (box k hk)
    linarith only [bound, tripleUpper rows ij jk hk]
  have t := c.textbook lower w free
  have plan := (CurveComparison.marking t.relations t.determined t.glued t.intersections lower short).marked
  have gap : 2.617 ≤ r := le_trans (by norm_num [G] : (2.617 : ℝ) ≤ G) high
  let geometry := c.curves.surface.geodesics.geometry
  obtain ⟨data, disjoint, rank⟩ := (geometry.ribbon lower c.sorted).reduce gap lower c.sorted w free
  have system := data.system gap lower c.sorted w free
  have graph := Six.classifyAll system disjoint data.signed rank
  have cuts := (plan.cuts mirror).oriented lower short
  exact ⟨lower, c.sorted, w, atlas.marking (x := x) geometry gap lower c.sorted w free
    (Pants.OrientedCuts.charts (u := geometry) cuts) (Mark.refineClassification graph)⟩

#print axioms CurveData.recover
end
end Klein.CellComparison

namespace Klein.Hexagonal.Comparison
open Stability MetricComparison CellComparison KleinMap
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 46000
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner

/-- A competitor with a large eigenvalue is a small deformation of the quartic. -/
theorem locate_curves (a : Family E) {p : Marking} (e : Y ≃ᵢ Glued p) {l : ℕ → ℝ}
    (t : CellComparison.CurveData a.chart.atlas (forget p) (first Y) l) (sys : 3.92932 < l 0) (high : G ≤ first Y) :
    Within a.chart.P Y := by
  letI : CompactSpace Y := e.symm.toHomeomorph.compactSpace
  obtain ⟨all,sorted,last,b,same⟩ := t.recover a.chart.mirrorLaw sys high
  obtain ⟨h,hit,r⟩ := b.localize_free (eig := objective) all sorted last (by
    intro z pos small accept
    rw [same z small] at accept
    change first (Glued reference) ≤ first (Glued (a.chart.P z)) at accept
    have drop := local_drop pos (a.matchMetric z pos small (a.above.le.trans accept))
    linarith only [accept,drop.2,pos])
  obtain ⟨i⟩ := (isometric (a.chart.P h) p).mp ((same h r).symm.trans hit)
  exact ⟨h,r,⟨i.trans e.symm⟩⟩

#print axioms locate_curves
end
end Klein.Hexagonal.Comparison
