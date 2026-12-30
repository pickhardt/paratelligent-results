import LCBoundary

/-! # Capping the neighborhood

The thickening retracts onto a graph with three crossings and six
arcs. At a concurrence the zero triangle can be inserted inside the
vertex disk. Filling that triangular disk restores the same surface.
A complementary annulus between the two remaining boundaries after
a hexagonal cap would force the ambient Euler characteristic to be
minus two. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Darts
variable {a : Cycles l} {i j k : ℕ} {m : Marks a i j k} {torus : ℕ → ℕ → ℕ → Prop}

structure Patch (a : Cycles l) (torus : ℕ → ℕ → ℕ → Prop) (i j k : ℕ) (caps : ℕ) where
  genus : ℕ
  holes : ℕ
  boundary : holes+caps=3
  euler : 2*genus+holes+caps+3 = 2+6
  inside : Set a.Point
  carries : ∀ b ∈ [i,j,k], ∀ t, a.path b t ∈ inside
  read : genus=1 → holes=1 → ∀ u v w, u<v → v<w → w<19 →
    (∀ t, a.path u t ∈ inside) → (∀ t, a.path v t ∈ inside) → (∀ t, a.path w t ∈ inside) →
    torus u v w

theorem Patch.handle (p : Patch a torus i j k 2) : Nonempty (Carrier torus i j k) := by
  have b := p.boundary
  have h := p.euler
  exact ⟨⟨fun u => ∀ t, a.path u t ∈ p.inside,p.carries,p.read (by omega) (by omega)⟩⟩

structure Outside (a : Cycles l) (u v : ℕ) where
  deficit : ℕ
  additive : 3-1+deficit = 4
  annulus : u = v → deficit = 0
  minimal : u ≠ v → ∀ r s, a.path u r ≠ a.path v s

theorem Outside.separate {u v : ℕ} (p : Outside a u v) :
    u ≠ v ∧ ∀ r s, a.path u r ≠ a.path v s := by
  have ne : u ≠ v := by
    intro e
    have h := p.annulus e
    have d := p.additive
    omega
  exact ⟨ne,p.minimal ne⟩

def success (p : Pattern a i j k) (d : Bool) :=
  circuit p.code d (p.T d false) = true ∧ circuit p.code d (p.T d true) = true ∧
    circuit p.code (!d) (p.S d).reverse = true

structure Thickening (m : Marks a i j k) (torus : ℕ → ℕ → ℕ → Prop) where
  faces : Faces m
  fill : ∀ d, success faces.p d → faces.idx (faces.p.T d false) = none →
    faces.idx (faces.p.T d true) = none → Nonempty (Patch a torus i j k 2)
  remaining : ∀ d, success faces.p d → faces.idx (faces.p.S d) = none →
    ∀ u v, faces.idx (faces.p.T d false) = some u → faces.idx (faces.p.T d true) = some v →
    Nonempty (Outside a u v)

#print axioms Patch.handle
#print axioms Outside.separate
end Darts

end Lifted
end
end Klein.Primitive
