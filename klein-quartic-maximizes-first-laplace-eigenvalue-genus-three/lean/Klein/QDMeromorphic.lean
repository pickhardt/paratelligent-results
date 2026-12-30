import QRBound

/-! Two classical facts about the compact smooth quartic, stated without
any cut surface, metric, harmonic field, or choice of representation.
A degree-one function on the cone is read in the adjunction frame.
The coordinates on the complement of X=0 omit precisely two points. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000

def Cone (p : Triple) := p ≠ 0 ∧ klein p = 0

structure ConeSection (U : Triple → Prop) (n : ℕ) (H : Triple → ℂ) : Prop where
  scale : ∀ p, U p → ∀ c : ℂ, c ≠ 0 → H (c • p) = c^n * H p
  hol : ∀ f : ℂ → Triple, (∀ i, Hol (fun t => f t i)) →
    (∀ᶠ t in 𝓝 (0:ℂ), U (f t)) → Hol (fun t => H (f t))

def Exterior (p : Triple) := Cone p ∧ p 0 ≠ 0

def Flex.left (p : Flex) (t : ℂ) := canonical (p.P t) (velocity p.P t)
def Flex.right (p : Flex) (t : ℂ) := canonical (p.Q t) (velocity p.Q t)

def ExtendsAt (H : Triple → ℂ) (L : ℂ → Triple) (m : ℕ) (f : Jets.F) :=
  Hol f ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), f t = t^m * H (L t)

structure CurveLaws where
  P : Flex
  Q : Flex
  constant : ∀ H, ConeSection Exterior 0 H → ∀ f g,
    ExtendsAt H P.left 0 f → ExtendsAt H Q.right 0 g →
    ∀ p, Exterior p → H p = H ![1,0,0]
  residues : ∀ H, ConeSection Exterior 1 H → ∀ (m n : ℕ) (f g : Jets.F),
    ExtendsAt H P.left (m+1) f → ExtendsAt H Q.right (n+1) g →
    Jets.coeff m f + Jets.coeff n g = 0

end
end Klein.Stability.Tiles.Triangulation
