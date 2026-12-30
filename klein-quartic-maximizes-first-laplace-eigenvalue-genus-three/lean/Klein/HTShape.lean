import HTMoments
import Cluster
namespace Klein.Spline
open MeasureTheory Real Set Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000

theorem shape {i : ℕ} (hi : i ∈ range 15) :
    (F i).good = true ∧ (K i).good = true ∧
    (F i).a + (F i).b + (F i).c = (F (i+1)).a ∧
    (F i).b + 2*(F i).c = (F (i+1)).b := by
  have h := List.all_eq_true.mp cells_ok i (List.mem_range.mpr (mem_range.mp hi))
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem positive {p : Quad} (g : p.good = true) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ p.ev x := by
  simp only [Quad.good,decide_eq_true_eq] at g
  have a : (0:ℝ) ≤ p.a := by exact_mod_cast g.1
  have b : (0:ℝ) ≤ 2*p.a+p.b := by exact_mod_cast g.2.1
  have c : (0:ℝ) ≤ (p.a:ℝ)+p.b+p.c := by exact_mod_cast g.2.2
  unfold Quad.ev
  linarith only [mul_nonneg a (sq_nonneg (1-x)),
    mul_nonneg b (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)),mul_nonneg c (sq_nonneg x)]

/-- s indexes the interval in the coordinate X = sinh(distance) = (i+s)/6. -/
def profile (i : ℕ) (s : ℝ) := (F i).ev s / 10^7
def slope (i : ℕ) (s : ℝ) := ((F i).b + 2*(F i).c*s)/10^7
def response (i : ℕ) (s : ℝ) := (K i).ev s / (10^7 * 26779329066)
theorem jet (i : ℕ) (s : ℝ) :
    HasDerivAt (profile i) (slope i s) s ∧
    HasDerivAt (slope i) (2*((F i).c:ℝ)/10^7) s := by
  constructor
  · unfold profile Quad.ev slope
    convert ((((hasDerivAt_id' s).const_mul ((F i).b : ℝ)).const_add ((F i).a : ℝ)).add
      (((hasDerivAt_id' s).pow 2).const_mul ((F i).c : ℝ))).div_const (10^7) using 1
    simp
    ring
  · unfold slope
    simpa using (((hasDerivAt_id' s).const_mul (2*((F i).c : ℝ))).const_add
      ((F i).b : ℝ)).div_const (10^7)

theorem joined {i : ℕ} (hi : i ∈ range 15) :
    profile i 1 = profile (i+1) 0 ∧ slope i 1 = slope (i+1) 0 := by
  have a := congrArg Int.cast (α:=ℤ) (β:=ℝ) (shape hi).2.2.1
  have b := congrArg Int.cast (α:=ℤ) (β:=ℝ) (shape hi).2.2.2
  push_cast at a b
  simp [profile,Quad.ev,slope,a,b]

theorem ends : slope 0 0 = 0 ∧ profile 15 0 = 0 ∧ slope 15 0 = 0 := by
  have p : (F 0).b = 0 ∧ (F 15).a = 0 ∧ (F 15).b = 0 := by decide +kernel
  simp [profile,slope,Quad.ev,p.1,p.2.1,p.2.2]

/-- The weak radial response is f + ((1+X²)f'' + 2Xf')/G.
The cell derivatives use s, hence d/dX = 6 d/ds. -/
theorem equation (i : ℕ) (s : ℝ) :
    response i s = profile i s +
      ((36+((i:ℝ)+s)^2)*(2*((F i).c : ℝ)/10^7)+2*(i+s)*slope i s)/G := by
  unfold profile slope response Quad.ev K G
  push_cast
  ring

def mass := ∑ i ∈ range 15, 2*(∫ x, profile i x ∂unitMeasure)/6
def diagTerm := ∑ i ∈ range 15, 2*(∫ x, profile i x * response i x ∂unitMeasure)/6

theorem cast_sum (f : ℕ → ℤ) :
    (∑ i ∈ range 15, (f i:ℝ)) = (((List.range 15).map f).sum:ℤ) := by
  have v (n : ℕ) : (∑ i ∈ range n, (f i:ℝ)) = (((List.range n).map f).sum:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp
  exact v 15

theorem exact_mass : mass = 3600001200 / 3600000000 := by
  have v (i : ℕ) : 2*(∫ x, profile i x ∂unitMeasure)/6 = (massI i:ℝ) / 3600000000 := by
    unfold profile massI
    rw [integral_div,zeroth]
    push_cast
    ring
  unfold mass
  simp_rw [v]
  rw [← Finset.sum_div, cast_sum, mass_ok]
  norm_num

theorem exact_diag : diagTerm = 145145345116569608090196032 / 964055846376000000000000000 := by
  have v (i : ℕ) : 2*(∫ x, profile i x * response i x ∂unitMeasure)/6 =
      (selfI i:ℝ) / 964055846376000000000000000 := by
    have t (x : ℝ) : profile i x * response i x =
        ((K i).ev x * (F i).ev x)/(10^14*26779329066) := by unfold profile response; ring
    simp_rw [t]
    rw [integral_div]
    change 2*((∫ x, (K i).ev x * ((F i).a+(F i).b*x+(F i).c*x^2) ∂unitMeasure) /
        (10^14*26779329066))/6 = _
    rw [weighted]
    unfold selfI
    push_cast
    ring
  unfold diagTerm
  simp_rw [v]
  rw [← Finset.sum_div,cast_sum,self_ok]
  norm_num
#print axioms exact_diag
end
end Klein.Spline
