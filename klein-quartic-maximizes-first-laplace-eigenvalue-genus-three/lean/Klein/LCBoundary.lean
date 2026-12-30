import LCSector

/-! # Reading capped and essential boundary components

The disk inequality uses Gauss–Bonnet in exterior angles.
For a noncollapsed hexagon the remaining geometric input is the
regular-polygon isoperimetric bound. Essential components give
periodic chains in a normalized upper half-plane. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Darts

variable {a : Cycles l} {i j k : ℕ}

structure Edge (a : Cycles l) (n : ℕ) (P turn : ℝ) (z : Coordinates)
    (index : Option ℕ) where
  disk : index = none → 0 ≤ turn-2*π ∧ ∀ t, z t % 2 = 0
  essential : ∀ b, index = some b → a.surface.simple b ∧
    Nonempty (Half.Chain n P (l b) turn) ∧ ∀ t, a.v b t % 2 = z t % 2

def Edge.triangle {P β z idx} (e : Edge a 3 P (3*(π-β)) z idx) :
    Triangle (Half.polygons a) P β z where
  index := idx
  disk h := ⟨by linarith only [(e.disk h).1],(e.disk h).2⟩
  essential b h := by
    obtain ⟨s,t,u⟩ := e.essential b h
    exact ⟨⟨Or.inl rfl,s,t⟩,u⟩

structure Cap (P t : ℝ) where
  θ : ℝ
  pos : 0 ≤ θ
  area : 0 < t-2*π
  regular : sin θ * cosh (P/12) = cos (π/6)
  maximum : t-2*π ≤ 4*π-6*(2*θ)

/-- The input about the lift of a disk uses its three incidences,
with no matrix entry or homological sign supplied. -/
structure Faces (m : Marks a i j k) where
  p : Pattern a i j k
  idx : List Arc → Option ℕ
  clockwise : ∀ d (w : List Arc), w.length = 3 → circuit p.code d w = true →
    Edge a 3 (w.map m.width).sum (p.turn true w) (p.hom w) (idx w)
  develop : ∀ d (w : List Arc), w.length = 3 → circuit p.code d w = true → idx w = none →
    Nonempty (Straight a i j k)
  reverse : ∀ d (w : List Arc), w.length = 6 → circuit p.code d w.reverse = true → w.Perm canonical →
    (∀ x, idx (p.T (!d) x) ≠ none) →
    Edge a 6 (w.map m.width).sum (p.turn false w) (p.hom w) (idx w)
  regular : ∀ d (w : List Arc), w.length = 6 → circuit p.code d w.reverse = true → w.Perm canonical →
    (∀ x, idx (p.T (!d) x) ≠ none) →
    idx w = none → Nonempty (Cap (w.map m.width).sum (p.turn false w))

namespace Faces
variable {m : Marks a i j k} (f : Faces m)

theorem six (d : Bool) (both : ∀ x, f.idx (f.p.T d x) ≠ none) (e : circuit f.p.code (!d) (f.p.S d).reverse = true) :
    ∃ h : Six (Half.polygons a) (l i+l j+l k) f.p.mean
      (fun t => a.v i t + a.v j t + a.v k t), h.diskCase → f.idx (f.p.S d) = none := by
  have h := (cover f.p.code d).2
  have n : (f.p.S d).length = 6 := h.length_eq
  have ess : ∀ x, f.idx (f.p.T (!(!d)) x) ≠ none := by simpa using both
  have u := f.reverse _ _ n e h ess
  have hp : ((f.p.S d).map m.width).sum = l i+l j+l k := m.hexWidth _ _
  rw [hp,f.p.hexTurn,f.p.full] at u
  cases b : f.idx (f.p.S d) with
  | some r =>
    obtain ⟨s,t,_⟩ := u.essential _ b
    exact ⟨.boundary r ⟨Or.inr rfl,s,t⟩,fun z => z.elim⟩
  | none =>
    have k := f.regular _ _ n e h ess b
    rw [hp,f.p.hexTurn] at k
    obtain ⟨c⟩ := k
    exact ⟨.disk c.θ c.pos c.area c.maximum c.regular (u.disk b).2,fun _ => rfl⟩

#print axioms six
end Faces
end Darts

end Lifted
end
end Klein.Primitive
