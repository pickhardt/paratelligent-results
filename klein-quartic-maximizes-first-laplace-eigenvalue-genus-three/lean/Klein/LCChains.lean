import LCHalf

/-! # Periodic convex boundaries produce annular circuits -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Half
open Annulus

theorem totals {n : ℕ} (m : n=3 ∨ n=6) (v : Fin n → Corner) :
    Circuit n (∑ i, (v i).p) (∑ i, (v i).h) (∑ i, (v i).turn) := by
  rcases m with rfl|rfl
  · simp only [Fin.sum_univ_three]
    exact Circuit.triangle (v 0) (v 1) (v 2)
  · have e (f : Fin 6 → ℝ) : ∑ i, f i =
        (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      simp
      ring
    rw [e,e,e]
    exact Circuit.hexagon (Circuit.triangle (v 0) (v 1) (v 2))
      (Circuit.triangle (v 3) (v 4) (v 5))

theorem Chain.circuit {n : ℕ} {p h a : ℝ} (q : Chain n p h a) (m : n=3 ∨ n=6) :
    Circuit n p h a := by
  have u := totals m (fun i => (q.v i).corner)
  simpa only [← q.perimeter_eq,← q.shift,show (∑ i,(q.v i).corner.turn) = a from q.turning.symm] using u

def polygons (a : Cycles l) : PolygonLaw a.surface where
  annulus n p t i := (n=3 ∨ n=6) ∧ a.surface.simple i ∧ Nonempty (Chain n p (l i) t)
  corners _ _ _ _ e := by
    obtain ⟨m,h,⟨w⟩⟩ := e
    exact ⟨h,w.circuit m⟩

#print axioms polygons
end Half

end Lifted
end
end Klein.Primitive
