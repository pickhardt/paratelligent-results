import MCHull

/-! # The one-holed and two-holed cases -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Hull
variable {C : Catalog a} {v : List (Option ℕ)} (g : Hull C i j k v)

include g in
theorem double (t : Option ℕ) (e : v = [none,none,t]) : caps v = 2 := by
  have hi := g.holes
  have lo := g.open_side
  have b : 2 ≤ caps v := by rw [e];cases t <;> simp [caps,List.count_cons]
  omega

def patch {torus : ℕ → ℕ → ℕ → Prop} (eq : C.supports = torus)
    (t : Option ℕ) (e : v = [none,none,t]) : Patch a torus i j k 2 where
  genus := C.genus g.S
  holes := C.holes g.S
  boundary := by rw [← g.double t e];exact g.holes
  euler := by have h := g.identity;rw [g.double t e] at h; exact h
  inside := C.inside g.S
  carries := g.carries
  read hg hh u v w _ _ _ hu hv hw := by
    rw [← eq]
    exact ⟨g.S,hg,hh,hu,hv,hw⟩

def outside (u w : ℕ) (e : v = [some u,some w,none]) : Outside a u w where
  deficit := (g.cut.cells.map SideRegion.cost).sum
  additive := by
    have h : C.holes g.S = 2 := by rw [g.cut.boundary,e]; rfl
    have f := g.cut.add
    rw [h,g.genus] at f
    omega
  annulus same := by
    have x : uncapped v = [u,u] := by rw [e,same];rfl
    obtain ⟨r,q,hr⟩ := g.cut.parallel u (by rw [g.genus]; decide) x
    have b := g.cut.flags.length_eq
    rw [q,List.map_cons,List.map_nil,x] at b
    have u : r.cuffs.length = 2 := by simpa using b
    rw [q]
    simp [SideRegion.cost,hr,u]
  minimal ne r s h := by
    have b : uncapped v = [u,w] := by rw [e];rfl
    have z := g.cut.minimal u (by rw [b]; simp) w (by rw [b];simp) ne
    exact (Nat.ne_of_gt ((a.surface.incidence _ _ ne).mpr ⟨r,s,h⟩)) z

#print axioms patch
#print axioms outside
end Hull

end Darts
end
end Klein.Primitive.Lifted
