import SixteenSheets
import Mathlib.Topology.IsLocalHomeomorph

/-! # Descending the universal cover to the cyclic cylinder

The real part of a Fermi coordinate is normalized arclength. A single
turn translates this coordinate by one. Integer invariance therefore
suffices to descend the covering map, and the resulting map on the
cylinder is again a local homeomorphism. -/
namespace Bolza.Tube
noncomputable section
variable {S X : Type}

def cylinderMap (a : ℝ → S) (z : ℂ) : S × ℝ := (a z.re, z.im)

theorem cylinder_onto {a : ℝ → S} (onto : Function.Surjective a) :
    Function.Surjective (cylinderMap a) := by
  rintro ⟨s,t⟩
  obtain ⟨r,rfl⟩ := onto s
  exact ⟨⟨r,t⟩, rfl⟩

theorem cylinder_fiber {a : ℝ → S}
    (period : ∀ r t : ℝ, a r = a t ↔ ∃ n : ℤ, r = t + (n:ℝ)) (z w : ℂ) :
    cylinderMap a z = cylinderMap a w ↔ ∃ n : ℤ, z = w + (n:ℂ) := by
  rw [cylinderMap, cylinderMap, Prod.mk.injEq, period]
  constructor
  · rintro ⟨⟨n,h⟩,i⟩
    exact ⟨n, Complex.ext h (by simpa using i)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨⟨n,rfl⟩, by simp⟩

variable [TopologicalSpace S] [TopologicalSpace X]

theorem cylinder_local {a : ℝ → S} (ha : IsLocalHomeomorph a) :
    IsLocalHomeomorph (cylinderMap a) := by
  have h : IsLocalHomeomorph (fun u : ℝ × ℝ => (a u.1, u.2)) := by
    intro u
    obtain ⟨e,he,rfl⟩ := ha u.1
    exact ⟨e.prod (PartialHomeomorph.refl ℝ), ⟨he,trivial⟩, rfl⟩
  exact h.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

theorem quotient_factor {a : ℝ → S} {q : ℂ → X} (ha : IsLocalHomeomorph a)
    (onto : Function.Surjective a)
    (period : ∀ r t : ℝ, a r = a t ↔ ∃ n : ℤ, r = t + (n:ℝ))
    (hq : IsLocalHomeomorph q)
    (deck : ∀ (z : ℂ) (n : ℤ), q (z + (n:ℂ)) = q z) :
    ∃ p : S × ℝ → X, IsLocalHomeomorph p ∧ ∀ z, p (cylinderMap a z) = q z := by
  have sur := cylinder_onto onto
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  let p := q ∘ s
  have eq (z : ℂ) : p (cylinderMap a z) = q z := by
    obtain ⟨n,hn⟩ := (cylinder_fiber period _ z).mp (hs (cylinderMap a z))
    exact (congrArg q hn).trans (deck z n)
  have localComp : IsLocalHomeomorph (p ∘ cylinderMap a) := (funext eq : p ∘ cylinderMap a = q).symm ▸ hq
  refine ⟨p,?_,eq⟩
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ, ← Set.image_univ_of_surjective sur]
  exact localComp.isLocalHomeomorphOn.of_comp_right (cylinder_local ha).isLocalHomeomorphOn

#print axioms quotient_factor
end
end Bolza.Tube
