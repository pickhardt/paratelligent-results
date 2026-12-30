import MCProfile
/-! # A single cut supplies faces, bank incidence and normal area -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

end Darts
open Passage
variable {lam : ℝ} {a : Cycles l} {W : Weak lam a.Point} {c : L}

def banks (q : Complement a.v id c) (i : ℕ) (b : Bool) :=
  q.cells.findIdx fun r => decide ((i,b) ∈ r.flags)

/-- Choose the numbers of the complementary regions by the position of
the corresponding oriented boundary flags. -/
structure Dissection (a : Cycles l) {W : Weak lam a.Point} (A : Spline.Area W) (c : L) where
  parts : Complement a.v id c
  root : ℕ
  paths : ∀ i ∈ c, ∀ b, ∃ w, Walk c (banks parts) root (banks parts i b) w
  period : ∀ w, Walk c (banks parts) root root w → ∃ z, ∀ j ∈ c,
    intersection z (a.v j) = (w.map (Passage.count j)).sum
  normal : c ≠ [] → (∃ f : ℕ → Bool, ∀ i ∈ c, f (banks parts i false) ≠ f (banks parts i true)) →
    (letI := A.measurable; Distance l W A.μ c.length (c.map l).sum)

namespace Dissection
variable {A : Spline.Area W} (d : Dissection a A c)

def network : Network a.v c where
  g := banks d.parts
  base := d.root
  connected := d.paths
  period := d.period

def division (D : ∀ c : L, c.Nodup → a.embedded c → Dissection a A c) :
    Division a W where
  complement r s n e := ⟨Complement.relabel n (D _ n e).parts⟩
  dual s n _ h := (D s n h).network.dual n
  cut s n ne h f w := by
    letI := A.measurable
    letI := A.finite
    exact ((D s n h).normal ne ⟨f,w⟩).regions A.area A.integrate

#print axioms division
end Dissection
end
end Klein.Primitive.Lifted
