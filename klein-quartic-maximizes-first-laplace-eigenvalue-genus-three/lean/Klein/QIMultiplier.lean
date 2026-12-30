import QIPencil

/-! A linear substitution preserving the zero set of the Klein quartic
multiplies its equation by a constant. Homogeneity handles x ≠ 0, and
univariate interpolation recovers the values on x = 0. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000
namespace Pencil

theorem good_ne {t : ℂ} (h : good t) : t ≠ 0 := by
  intro ht
  subst t
  obtain ⟨r,s,_,ne,_,_,hr,hs,_⟩ := h
  simp [line] at hr hs
  exact ne (hr.trans hs.symm)

variable (A : M) (pres : ∀ p : Triple, klein p = 0 → klein (paint A p) = 0)

include pres

theorem lift_affine (p : Triple) (h : p 0 ≠ 0) :
    klein (paint A p) = dK (paint A Z) (paint A X) * klein p := by
  have e : p = p 0 • (X + (-p 1 / p 0) • Y + (p 2 / p 0) • Z) := by
    funext i
    fin_cases i <;> simp [X,Y,Z] <;> field_simp
  conv_lhs => rw [e,paint_smul,klein_smul,affine A pres]
  conv_rhs => rw [e,klein_smul]
  ring

theorem whole (p : Triple) :
    klein (paint A p) = dK (paint A Z) (paint A X) * klein p := by
  by_cases h : p 0 ≠ 0
  · exact lift_affine A pres p h
  push_neg at h
  let a := dK (paint A Z) (paint A X)
  let u := paint A p
  let v := paint A X
  have e (t : ℂ) : klein (paint A (p+t • X)) - a * klein (p+t • X) =
      poly (klein u - a * klein p) (dK u v - a * dK p X)
        (mixed u v - a * mixed p X) (dK v u - a * dK X p) (klein v - a * klein X) t := by
    rw [paint_add,paint_smul]
    change klein (u+t • v) - a * klein (p+t • X) = _
    rw [expand,expand]
    unfold poly
    ring
  have r := interpolate (a:=klein u - a * klein p) (b:=dK u v - a * dK p X)
      (c:=mixed u v - a * mixed p X) (d:=dK v u - a * dK X p) (e:=klein v - a * klein X)
      (fun t ht => by
        rw [← e t]
        exact sub_eq_zero.mpr (lift_affine A pres _ (by simp [h,X,good_ne ht])))
  simpa only [zero_smul,add_zero] using sub_eq_zero.mp ((e 0).trans (r.2 0))

end Pencil

theorem multiplier (A : M) (pres : ∀ p : Triple, klein p = 0 → klein (paint A p) = 0) :
    ∃ δ : ℂ, ∀ p : Triple, klein (paint A p) = δ * klein p :=
  ⟨_, Pencil.whole A pres⟩

#print axioms multiplier
end
end Klein.Stability.Symmetry.Canonical
