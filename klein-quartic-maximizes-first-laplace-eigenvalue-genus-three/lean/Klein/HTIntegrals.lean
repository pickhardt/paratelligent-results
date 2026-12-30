import HTShape
namespace Klein.Spline
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 20000

abbrev square := unitMeasure.prod unitMeasure

def weight (f k : Quad) (p : ℝ × ℝ) := f.ev p.1 * k.ev p.2

def rad (i j : ℕ) (e : ℤ) (c : ℝ) (p : ℝ × ℝ) :=
  let x := (i:ℝ)+p.1
  let y := (j:ℝ)+p.2
  1-c^2+1/36*x^2+1/36*y^2+2*(e:ℝ)*c/36*x*y

theorem ok2 {f : ℝ × ℝ → ℝ} (h : Continuous f) : Integrable f square := by
  unfold square unitMeasure
  rw [Measure.prod_restrict]
  exact h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem weight_int (f k : Quad) :
    (∫ p, weight f k p ∂square) = (moments f).a/60*((moments k).a/60:ℝ) := by
  unfold weight square
  rw [integral_prod_mul f.ev k.ev,zeroth,zeroth]

theorem rad_int (i j : ℕ) (f k : Quad) (e : ℤ) (c : ℝ) :
    (∫ p, weight f k p * rad i j e c p ∂square) =
    (1-c^2)*(((shift i f).a:ℝ)/60*((shift j k).a/60:ℝ)) +
    1/36*((shift i f).c/60*((shift j k).a/60:ℝ)) +
    1/36*((shift i f).a/60*((shift j k).c/60:ℝ)) +
    2*(e:ℝ)*c/36*((shift i f).b/60*((shift j k).b/60:ℝ)) := by
  let X := fun x : ℝ => f.ev x * (i+x)
  let Y := fun x : ℝ => k.ev x * (j+x)
  let U := fun x : ℝ => f.ev x * (i+x)^2
  let V := fun x : ℝ => k.ev x * (j+x)^2
  let P := fun a b (p : ℝ × ℝ) => (a : ℝ → ℝ) p.1 * (b : ℝ → ℝ) p.2
  have a : Integrable (P f.ev k.ev) square := ok2 (by unfold P Quad.ev;fun_prop)
  have b : Integrable (P U k.ev) square := ok2 (by unfold P U Quad.ev;fun_prop)
  have d : Integrable (P f.ev V) square := ok2 (by unfold P V Quad.ev;fun_prop)
  have g : Integrable (P X Y) square := ok2 (by unfold P X Y Quad.ev;fun_prop)
  have z (p : ℝ × ℝ) : weight f k p * rad i j e c p =
      (1-c^2)*P f.ev k.ev p+1/36*P U k.ev p+1/36*P f.ev V p+2*(e:ℝ)*c/36*P X Y p := by
    unfold weight rad P U V X Y
    ring
  simp_rw [z]
  have m := (a.const_mul (1-c^2)).add'' (b.const_mul (1/36))
  have n := m.add'' (d.const_mul (1/36))
  rw [integral_add n (g.const_mul _),integral_add m (d.const_mul _),
    integral_add (a.const_mul _) (b.const_mul _)]
  have rule (f g : ℝ → ℝ) : (∫ p, P f g p ∂square) =
      (∫ s, f s ∂unitMeasure)*(∫ t, g t ∂unitMeasure) := integral_prod_mul f g
  simp only [integral_const_mul,rule]
  unfold X Y U V
  rw [translate2,translate2,translate1,translate1,zeroth,zeroth]
  rfl

theorem tangent_int (i j : ℕ) (f k : Quad) (e : ℤ) (c r : ℝ) :
    (∫ p, weight f k p * (3*r-r^3*rad i j e c p) ∂square) =
      3*r*(((moments f).a:ℝ)/60*((moments k).a/60:ℝ)) -
      r^3*(∫ p, weight f k p * rad i j e c p ∂square) := by
  have h (p : ℝ × ℝ) : weight f k p * (3*r-r^3*rad i j e c p) =
      3*r*weight f k p - r^3*(weight f k p * rad i j e c p) := by ring
  simp_rw [h]
  rw [integral_sub (ok2 (by unfold weight Quad.ev; fun_prop))
    (ok2 (by unfold weight rad Quad.ev; fun_prop)),integral_const_mul,integral_const_mul,weight_int]
#print axioms rad_int
end
end Klein.Spline
