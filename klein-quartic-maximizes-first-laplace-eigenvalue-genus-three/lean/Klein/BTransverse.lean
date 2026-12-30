import BWordSides

namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! Two transverse geodesics realize all four sign pairs arbitrarily
far from both axes. This applies before imposing any length bounds. -/
open Darts.Project Real
variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface}
    {a : Anchored D} {i j : ℕ} {r s : ℝ}

variable (J : Frames a)

theorem cross_height (p : C.path i r = C.path j s) (z : ℝ) :
    J.height j ((J.T (a.coding.sheet j s * (a.coding.sheet i r)⁻¹)).L
      (a.coding.lifted i (z+r))) = sinh z * det (C.tangent j s) (C.tangent i r) := by
  apply mul_left_cancel₀ (sinh_pos_iff.mpr (show (0:ℝ) < 1 by norm_num)).ne'
  rw [←J.signed j _ s,← J.move i r (z+r),←J.mul,mul_assoc,inv_mul_cancel,mul_one,
    ← J.move j s s,← J.move j s (1+s),p,(J.T _).volume,(J.F _).volume]
  simp only [sub_self,add_sub_cancel_right,ray,sinh_zero,cosh_zero,det3,det]
  ring

theorem all_heights (p : C.path i r = C.path j s) (ne : i ≠ j) (x y : ℝ) :
    ∃ u, upper u ∧ J.height i u = x ∧
      J.height j ((J.T (a.coding.sheet j s * (a.coding.sheet i r)⁻¹)).L u) = y := by
  let g := a.coding.sheet j s * (a.coding.sheet i r)⁻¹
  obtain ⟨d,e,pos,z⟩ := J.level i x
  let b := (y - J.height j ((J.T g).L e)) / d
  let t := arsinh (b / det (C.tangent j s) (C.tangent i r))
  refine ⟨_,(z (t+r)).1,(z (t+r)).2,?_⟩
  rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,cross_height J p]
  unfold t
  rw [sinh_arsinh,div_mul_cancel₀ _ (C.transverse j i ne.symm s r p.symm)]
  exact (congrArg (· + J.height j ((J.T g).L e)) (mul_div_cancel₀ _ pos.ne')).trans (sub_add_cancel _ _)

def Clear (J : Frames a) (i j : ℕ) : Prop :=
  ∃ w : ℝ, ∀ g, ∃ b c : Bool, ∀ p, upper p →
    (if b then w < J.height i p else J.height i p < -w) →
    ¬ (if c then w < J.height j ((J.T g).L p) else J.height j ((J.T g).L p) < -w)

theorem Clear.disjoint {J : Frames a} (h : Clear J i j) (ne : i ≠ j) :
    C.path i r ≠ C.path j s := by
  intro p
  obtain ⟨w,f⟩ := h
  obtain ⟨b,c,k⟩ := f (a.coding.sheet j s * (a.coding.sheet i r)⁻¹)
  let q (b : Bool) := if b then w+1 else -w-1
  obtain ⟨u,hu,l,t⟩ := all_heights J p ne (q b) (q c)
  exact k u hu (by rw [l];cases b <;> simp [q]) (by rw [t];cases c <;> simp [q])

#print axioms Clear.disjoint
end
end Klein.CellComparison
