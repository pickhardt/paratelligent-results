import HTAlgebra
import GTStep
import GTDiagonal

namespace Klein.Spline
open Real Set Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def derivC (x : ℝ) := 0.62 + 3.34*(x-0.79) + 12*(x-0.79)^2

theorem deriv_pos (x : ℝ) : 0 ≤ derivC x := by
  unfold derivC
  linarith only [sq_nonneg (x-0.79+3.34/24)]

theorem diff (x : ℝ) : HasDerivAt cubic (derivC x) x := by
  have h := (hasDerivAt_id' x).sub_const (0.79:ℝ)
  unfold cubic derivC
  convert ((((h.const_mul (0.62:ℝ)).const_add (0.68675:ℝ)).add
    ((h.pow 2).const_mul (1.67:ℝ))).add ((h.pow 3).const_mul 4)) using 1
  simp
  ring

theorem inc : Monotone cubic := fun _ _ h => Torus.increase diff h (fun x _ _ => deriv_pos x)

theorem bound {x y u : ℝ} (xy : x ≤ y) (h : ∀ z, x ≤ z → z ≤ y → derivC z ≤ u) :
    cubic y - cubic x ≤ u*(y-x) := by
  have v := Torus.increase (f:=fun t => t*u - cubic t) (g:=fun t => u - derivC t)
    (fun t => by simpa using ((hasDerivAt_id' t).mul_const u).sub (diff t))
    xy (fun t p q => sub_nonneg.mpr (h t p q))
  change x*u-cubic x ≤ y*u-cubic y at v
  linarith

theorem ratio {m z : ℝ} (lo : 0.77 ≤ m) (hi : m ≤ 0.82) (zm : m ≤ z)
    (zu : z ≤ m + 0.004) : 4.9*derivC z ≤ 3.34 + 24*(m-0.79) := by
  have h : derivC z ≤ derivC (m+0.004) := by
    unfold derivC
    linarith only [mul_nonneg (sub_nonneg.mpr zu)
      (show 0 ≤ 3.34+12*(z-0.79+(m+0.004-0.79)) by linarith)]
  unfold derivC at h ⊢
  linarith only [h,lo,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem two {x y u : ℝ}
    (lo : 0.77 ≤ (x+y)/2) (hi : (x+y)/2 ≤ 0.82)
    (h : (x+y)/2 ≤ u) (s : u ≤ (x+y)/2+0.004)
    (r : 2*(u-(x+y)/2) ≤ 4.9*((x-y)/2)^2) :
    2*cubic u ≤ cubic x + cubic y := by
  let m := (x+y)/2
  let d := (x-y)/2
  let B := 3.34+24*(m-0.79)
  have v := bound (u:=B/4.9) h (fun z a b =>
    (le_div_iff₀ (by norm_num : (0:ℝ) < 4.9)).mpr (by rw [mul_comm];exact ratio lo hi a (b.trans s)))
  have p : 0 ≤ B := by unfold B m; linarith
  have e : cubic x + cubic y - 2*cubic m = B*d^2 := by
    unfold B m d cubic
    ring
  change cubic u - cubic m ≤ B/4.9*(u-m) at v
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 4.9)] at v
  change 2*(u-m) ≤ 4.9*d^2 at r
  have k := mul_le_mul_of_nonneg_left r p
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4.9)
  linear_combination 2*v + k - 4.9*e

theorem slow {x y : ℝ} (lo : 0.77 ≤ x) (xy : x ≤ y) (hi : y ≤ 0.85) :
    cubic y - cubic x ≤ y-x := by
  have h := bound (u:=1) xy (by
    intro z p q
    unfold derivC
    linarith only [lo,hi,p,q,mul_nonneg (sub_nonneg.mpr (lo.trans p))
      (sub_nonneg.mpr (q.trans hi))])
  simpa using h
#print axioms two
end
end Klein.Spline
