import BLocal
import BEmbedded
import BWordBorder
import ACurves

namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! Build the catalog, the boundary triples, and the original curve record
using a single plane, surface topology and table of crossing triples. -/
variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface}
    {a : Anchored D} {i j : ℕ} {r s : ℝ}

variable {lam : ℝ}

theorem continuous_path (J : Frames a) (T : TopologyOn a) (i : ℕ) :
    letI := T.space; Continuous (C.path i) := by
  letI := T.space
  have c : Continuous (a.coding.lifted i) := by
    change Continuous (fun r => a.frame (C.path i 0) (ray r (C.tangent i 0)))
    simp_rw [← J.frame]
    apply (J.F _).L.continuous.comp
    unfold ray
    fun_prop
  have e : C.proj a.origin ∘ a.coding.lifted i = C.path i := funext (a.coding.over i)
  rw [←e]
  exact T.continuous.comp_continuous c (a.coding.plane i)

structure Plane (lam : ℝ) (l : ℕ → ℝ) where
  cycles : Cycles l
  form : Weak lam cycles.Point
  area : Spline.Area form
  deck : Pants.Weave.Deck cycles.surface
  anchor : Anchored deck
  frames : Frames anchor
  top : TopologyOn anchor
  cut : ∀ c : L, c.Nodup → cycles.embedded c → Banks top area c

namespace Plane
variable (p : Plane lam l)
def empty : Banks p.top p.area [] := p.cut [] (by simp) (by simp [Cycles.embedded])

theorem connected : letI := p.top.space; IsPreconnected (univ : Set p.cycles.Point) :=
  p.empty.patches.full

theorem localSpace : letI := p.top.space; LocallyConnectedSpace p.cycles.Point :=
  p.top.local_space p.empty

end Plane

variable (p : Plane lam l)
local instance : TopologicalSpace p.cycles.Point := p.top.space
local instance : LocallyConnectedSpace p.cycles.Point := p.localSpace

structure Regions where
  draw : ∀ q : Triple p.cycles, Drawing p.anchor q
  embed : ∀ q, Embedding p.frames (draw q)
  polygons : ∀ q : Triple p.cycles, p.anchor.Polygons p.frames q.m

namespace Regions
variable {p} (g : Regions p)

def borders (q : Triple p.cycles) : Boundaries (domains g.draw) p.anchor.sheets q.m where
  small := p.anchor.small q.m
  large := p.anchor.large q.m
  triangle := (g.polygons q).triangle
  hexagon := (g.polygons q).hexagon
  region := (Embedding.cell g.draw g.embed q).neighborhood p.connected
    (continuous_path p.frames p.top)

def curves : CurveComparison.Curves lam l where
  cycles := p.cycles
  form := p.form
  area := p.area
  deck := p.deck
  anchor := p.anchor
  frames := p.frames
  top := p.top
  cut := p.cut
  domains := domains g.draw
  borders i hi j hj k hk si sj sk m :=
    ⟨g.borders ⟨i,j,k,hi,hj,hk,si,sj,sk,m⟩⟩

#print axioms curves
end Regions
end
end Klein.CellComparison
