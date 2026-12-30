import QHCount

/-! A lift fixing the first coordinate vector is determined by its
quartic multiplier. Values along two lines through this vertex
suffice to recover both remaining columns. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

structure FixedVertex where
  A : M
  δ : ℂ
  nz : δ ≠ 0
  law : ∀ p, klein (paint A p) = δ * klein p
  first : paint A Pencil.X = Pencil.X

namespace FixedVertex
variable (r : FixedVertex)

private theorem line_values (z : ℂ) (q : Triple)
    (h : ∀ t : ℂ, klein (q + t • Pencil.X) = r.δ * klein (![0,1,z] + t • Pencil.X)) :
    q 0 = 0 ∧ q 1 = r.δ ∧ r.δ^2 * q 2 = z ∧ q 2^3 = r.δ * z^3 := by
  have a := h 0
  have b := h 1
  have c := h (-1)
  have d := h 2
  simp [klein,Pencil.X] at a b c d
  have h1 : q 1 = r.δ := by linear_combination (d - 3*b + 3*a - c)/6
  have h0 : q 0 = 0 := by
    apply mul_right_cancel₀ (show q 1 ≠ 0 from h1 ▸ r.nz)
    linear_combination (b + c - 2*a)/6
  simp [h0,h1] at a b
  refine ⟨h0,h1,?_,?_⟩
  · apply mul_left_cancel₀ r.nz
    linear_combination a
  · linear_combination b - a

theorem columns (z : ℂ) :
    let q := paint r.A ![0,1,z]
    q 0 = 0 ∧ q 1 = r.δ ∧ r.δ^2 * q 2 = z ∧ q 2^3 = r.δ * z^3 := by
  apply r.line_values
  intro t
  have e := r.law (![0,1,z] + t • Pencil.X)
  rwa [paint_add,paint_smul,r.first] at e

theorem seventh : r.δ^7 = 1 := by
  let q := paint r.A ![0,1,1]
  obtain ⟨_,_,a,b⟩ := r.columns 1
  have e : q 2 ^ 3 = r.δ := by simpa [q] using b
  calc
    r.δ^7 = (r.δ^2)^3 * r.δ := by ring
    _ = (r.δ^2 * q 2)^3 := by rw [mul_pow,e]
    _ = 1 := by rw [show r.δ^2 * q 2 = 1 from a,one_pow]

theorem determined (s : FixedVertex) (e : r.δ = s.δ) : r.A = s.A := by
  have h (z : ℂ) : paint r.A ![0,1,z] = paint s.A ![0,1,z] := by
    obtain ⟨a,b,c,_⟩ := r.columns z
    obtain ⟨d,f,g,_⟩ := s.columns z
    rw [e] at b c
    funext i
    fin_cases i
    · exact a.trans d.symm
    · exact b.trans f.symm
    · exact mul_left_cancel₀ (pow_ne_zero 2 s.nz) (c.trans g.symm)
  funext i j
  have x := congrFun (r.first.trans s.first.symm) i
  have y := congrFun (h 0) i
  have w := congrFun (h 1) i
  simp [paint,Pencil.X,Fin.sum_univ_three] at x y w
  fin_cases j
  · exact x
  · exact y
  · rw [y] at w
    exact add_left_cancel w

end FixedVertex
end
end Klein.Stability.Tiles.Triangulation
