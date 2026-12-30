import AMarkGroup
import AMarkLift

/-! # A height function on the integral slope lattice -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace Handle
open SpinLift
variable {H : Type} [Group H]

namespace Homology
variable (D : Homology H) (R : Representation H)

def fiber (z : Slope) (g : H) :=
  primary g ∧ D.ab g = embed (D.ab D.a) (D.ab D.b) z

def height (z : Slope) : ℝ := by
  classical
  exact if h : ∃ g, D.fiber z g then |tr (R.rho (Classical.choose h))| else 0

theorem eval {z : Slope} {g : H} (e : D.fiber z g) :
    D.height R z = |tr (R.rho g)| := by
  have h : ∃ x, D.fiber z x := ⟨_,e⟩
  rw [height,dif_pos h]
  obtain ⟨p,q⟩ := Classical.choose_spec h
  rw [R.conjugate (D.nielsen _ _ p e.1 (q.trans e.2.symm))]

theorem inverse_fiber {z : Slope} {g : H} (e : D.fiber z g) : D.fiber (-z) g⁻¹ := by
  refine ⟨e.1.reverse,?_⟩
  rw [D.reverse,e.2,embed_neg]

theorem invariant (z : Slope) : D.height R (-z) = D.height R z := by
  by_cases h : ∃ g, D.fiber z g
  · obtain ⟨g,e⟩ := h
    rw [D.eval R e,D.eval R (D.inverse_fiber e),R.rev_trace]
  · have k : ¬ ∃ g, D.fiber (-z) g := by
      rintro ⟨g,e⟩
      exact h ⟨g⁻¹,by simpa only [neg_neg] using D.inverse_fiber e⟩
    simp only [height,dif_neg h,dif_neg k]

theorem sum_value {x y : H} {s t : Slope} (d : generate x y)
    (e : D.fiber s x) (f : D.fiber t y) :
    D.height R (s+t) = |tr (Axis.mul (R.rho x) (R.rho y))| := by
  rw [← R.mult]
  exact D.eval R ⟨d.product,by rw [D.add,e.2,f.2,embed_add]⟩

theorem sub_value {x y : H} {s t : Slope} (d : generate x y)
    (e : D.fiber s x) (f : D.fiber t y) :
    D.height R (s-t) = |tr (Axis.mul (R.rho x) (R.rho y⁻¹))| := by
  rw [← R.mult]
  exact D.eval R ⟨d.difference,by rw [D.add,D.reverse,e.2,f.2,embed_sub,sub_eq_add_neg]⟩

#print axioms invariant
#print axioms sum_value
#print axioms sub_value
end Homology
end Handle
end
end Klein.Spline.Deck.Patches.Window

