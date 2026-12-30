import MGFlight

/-! In one fixed frame, a nontrivial deck element moves every point.
The section and the lifts are taken from the same system of centered frames. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

structure Anchored (D : Weave.Deck C.surface) where
  origin : C.Point
  identify : D.Γ ≃ C.Deck
  compose : ∀ u v p, C.act origin (identify (u*v)) p =
    C.act origin (identify u) (C.act origin (identify v) p)
  identity : ∀ p, C.act origin (identify 1) p = p
  faithful : ∀ u v, (∀ p, C.act origin (identify u) p = C.act origin (identify v) p) → u = v
  center : ∀ x, C.proj x Lifted.base = x
  frame : C.Point → Space → Space
  plane : ∀ x p, upper p → upper (frame x p)
  project : ∀ x p, upper p → C.proj origin (frame x p) = C.proj x p
  axial : ∀ i r, let x := C.path i 0
    let v := C.tangent i 0
    C.act origin (identify (D.axis i)) (frame x (ray r v)) =
      frame x (ray (r+l i) v)

namespace Anchored
variable (a : Anchored D)

theorem fixed {p : Space} (hp : upper p) {u : D.Γ}
    (h : C.act a.origin (a.identify u) p = p) : u = 1 := by
  apply a.faithful
  intro w
  rw [a.identity]
  by_contra bad
  obtain ⟨i,k,pk,d⟩ := C.normal a.origin (a.identify u) ⟨w,bad⟩
  have e := d p
  rw [h] at e
  have v := C.positive a.origin (a.identify u) p hp
  have b := lower v (k*l i)
  rw [←e,v.1] at b
  have pos : 0 < (k:ℝ) * l i := mul_pos (by exact_mod_cast pk) (C.positiveLength i)
  have r : 1 < cosh (k*l i) := by
    rw [← Real.cosh_zero,cosh_lt_cosh,abs_zero,abs_of_pos pos]
    exact pos
  exact not_lt_of_ge b r

theorem free (p : Space) (hp : upper p) :
    Function.Injective (fun u => C.act a.origin u p) := by
  intro u v
  obtain ⟨r,rfl⟩ := a.identify.surjective u
  obtain ⟨s,rfl⟩ := a.identify.surjective v
  intro h
  change C.act a.origin (a.identify r) p = C.act a.origin (a.identify s) p at h
  have e : s⁻¹ * r = 1 := by
    apply a.fixed hp
    rw [a.compose,h,←a.compose,inv_mul_cancel,a.identity]
  exact congrArg a.identify (inv_mul_eq_one.mp e).symm

def coding : Coding D where
  origin := a.origin
  identify := a.identify
  compose := a.compose
  free := a.free
  sectionPt x := a.frame x Lifted.base
  normalized x := a.plane x _ baseOk
  sectionProj x := by
    rw [a.project x _ baseOk]
    exact a.center x
  lifted i t := a.frame (C.path i 0) (ray t (C.tangent i 0))
  plane i t := a.plane _ _ (Lifted.valid (C.speed i 0) t)
  over i t := by rw [a.project _ _ (Lifted.valid (C.speed i 0) t),C.exponential,zero_add]
  translate i t := (a.axial i t).symm

#print axioms coding
end Anchored
end
end Klein.Pants.Weave.Paving
