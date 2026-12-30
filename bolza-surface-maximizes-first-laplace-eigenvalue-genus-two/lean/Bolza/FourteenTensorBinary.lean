import FourteenTensorData

/-! Binary quadratic and quartic coefficients, ordered by increasing
power of the second variable. A diagonal polynomial determines its
coefficients by evaluation on three or five vectors respectively. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

structure Bin₂ where
  a : ℂ
  b : ℂ
  c : ℂ

structure Bin₄ where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ

def Bin₂.poly (q : Bin₂) (u v : ℂ) := q.a*u^2 + q.b*u*v + q.c*v^2

def Bin₄.poly (q : Bin₄) (u v : ℂ) :=
  q.a*u^4 + q.b*u^3*v + q.c*u^2*v^2 + q.d*u*v^3 + q.e*v^4

def Bin₂.sq (q : Bin₂) := ‖q.a‖^2 + ‖q.b‖^2/2 + ‖q.c‖^2

def Bin₄.sq (q : Bin₄) :=
  ‖q.a‖^2 + ‖q.b‖^2/4 + ‖q.c‖^2/6 + ‖q.d‖^2/4 + ‖q.e‖^2

def vec (u v : ℂ) : Pair ℂ := fun i => if i then v else u

theorem Bin₂.unique {f g : Bin₂}
    (h : ∀ z : Pair ℂ, f.poly (z false) (z true) = g.poly (z false) (z true)) : f = g := by
  have a := h (vec 1 0)
  have c := h (vec 0 1)
  have b := h (vec 1 1)
  simp [vec,poly] at a b c
  obtain ⟨u,v,w⟩ := f
  obtain ⟨x,y,z⟩ := g
  dsimp only at a b c
  subst x z
  simp at b
  rw [b]

theorem Bin₄.unique {f g : Bin₄}
    (h : ∀ z : Pair ℂ, f.poly (z false) (z true) = g.poly (z false) (z true)) : f = g := by
  have a := h (vec 1 0)
  have e := h (vec 0 1)
  have h₁ := h (vec 1 1)
  have h₂ := h (vec 1 (-1))
  have h₃ := h (vec 1 2)
  simp [vec,poly] at a e h₁ h₂ h₃
  have c : f.c = g.c := by linear_combination (h₁+h₂)/2 - a - e
  have d : f.d = g.d := by linear_combination (h₃-2*h₁+a-2*c-14*e)/6
  have b : f.b = g.b := by linear_combination h₁ - a - c - d - e
  cases f
  cases g
  dsimp only at a b c d e
  rw [a,b,c,d,e]

#print axioms Bin₂.unique
#print axioms Bin₄.unique
end
end Bolza.ChartTensor
