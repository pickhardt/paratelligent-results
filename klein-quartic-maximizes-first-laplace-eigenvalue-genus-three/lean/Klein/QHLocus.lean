import QINormal

/-! The simultaneous zeroes of the quartic and its Hessian. Away from
the three coordinate vertices, use the cyclic ratios of the three
monomials of the quartic. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000

private theorem coordinate_point (p : Triple) (hn : p ≠ 0)
    (i : Fin 3) (h : ∀ j, j ≠ i → p j = 0) :
    ∃ t : Fin 3, SamePoint p (fun j => if j=t then 1 else 0) := by
  have nz : p i ≠ 0 := by
    intro k
    apply hn
    funext j
    by_cases e : j=i
    · exact e.symm ▸ k
    · exact h j e
  refine ⟨i,p i,nz,?_⟩
  funext j
  by_cases e : j=i
  · simp [e]
  · simp [h j e,e]

private theorem vertices (p : Triple) (hn : p ≠ 0) (hp : klein p = 0)
    (h : p 0 = 0 ∨ p 1 = 0 ∨ p 2 = 0) :
    ∃ t : Fin 3, SamePoint p (fun j => if j=t then 1 else 0) := by
  rcases h with h|h|h
  · simp [klein,h] at hp
    rcases hp with k|k
    · exact coordinate_point p hn 2 (by intro i;fin_cases i <;> simp [h,k])
    · exact coordinate_point p hn 1 (by intro i;fin_cases i <;> simp [h,k])
  · simp [klein,h] at hp
    rcases hp with k|k
    · exact coordinate_point p hn 0 (by intro i;fin_cases i <;> simp [h,k])
    · exact coordinate_point p hn 2 (by intro i;fin_cases i <;> simp [h,k])
  · simp [klein,h] at hp
    rcases hp with k|k
    · exact coordinate_point p hn 1 (by intro i;fin_cases i <;> simp [h,k])
    · exact coordinate_point p hn 0 (by intro i;fin_cases i <;> simp [h,k])

private theorem ratios (u t : ℂ) (hu : u ≠ 0) (ht : t ≠ 0)
    (p : u + 1 + t = 0) (q : 5 - u - 1/t - t/u = 0) :
    u^3 - 5*u^2 - 8*u - 1 = 0 := by
  have h : 5*t*u - u^2*t - u - t^2 = 0 := by
    field_simp at q
    linear_combination q
  linear_combination h + (u^2 - 6*u - 1 + t) * p

theorem locus (p : Triple) (hn : p ≠ 0) (hp : klein p = 0)
    (hh : 5*p 0^2*p 1^2*p 2^2 - p 0^5*p 2 - p 1^5*p 0 - p 2^5*p 1 = 0) :
    (∃ i : Fin 3, SamePoint p (fun j => if j=i then 1 else 0)) ∨
    ∃ u y : ℂ, u^3-5*u^2-8*u-1=0 ∧ y^7 = -1 / (u^2*(u+1)) ∧
      SamePoint p ![1,y,1/(y^2*u)] := by
  by_cases zero : p 0 = 0 ∨ p 1 = 0 ∨ p 2 = 0
  · exact Or.inl (vertices p hn hp zero)
  push_neg at zero
  obtain ⟨hx,hy,hz⟩ := zero
  let u := p 0^3/(p 1^2*p 2)
  let t := p 2^2*p 0/p 1^3
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero 3 hx) (mul_ne_zero (pow_ne_zero _ hy) hz)
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hz) hx) (pow_ne_zero _ hy)
  have eq : u + 1 + t = 0 := by
    unfold u t
    unfold klein at hp
    field_simp
    linear_combination (p 1)^2 * hp
  have h : 5 - u - 1/t - t/u = 0 := by
    unfold u t
    field_simp
    linear_combination (p 0)^2 * (p 1)^3 * p 2 * hh
  refine Or.inr ⟨u,p 1/p 0,ratios u t hu ht eq h,?_,p 0,hx,?_⟩
  · rw [show u+1 = -t by linear_combination eq]
    unfold u t
    field_simp
    ring
  · funext i
    fin_cases i <;> simp [u] <;> field_simp
    ring

#print axioms locus
end
end Klein.Stability.Tiles.Triangulation
