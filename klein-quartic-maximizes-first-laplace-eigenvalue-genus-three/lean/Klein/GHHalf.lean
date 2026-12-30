import CircuitBounds

/-! # Two triangular boundary estimates combine without differentiating arcosh

For U = sinh u and V = sinh v one has
(UV+d)² ≤ (U²+d)(V²+d) for every d ≥ 0. Setting d = 1 − a²
gives the midpoint estimate for the straightened lengths, including
the limiting case in which one hyperbolic cosine equals one.
-/
namespace Klein.Short
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 15000

private theorem sinh_product {a u v x y : ℝ} (ha : a^2 ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : cosh u ≤ a * cosh x) (hv : cosh v ≤ a * cosh y) :
    sinh u * sinh v + (1-a^2) ≤ a^2 * sinh x * sinh y := by
  let d := 1-a^2
  have hd : 0 ≤ d := sub_nonneg.mpr ha
  have m (r s : ℝ) (h : cosh r ≤ a * cosh s) : sinh r ^ 2 + d ≤ a^2 * sinh s ^ 2 := by
    rw [sinh_sq,sinh_sq]
    unfold d
    linarith only [pow_le_pow_left₀ (cosh_pos _).le h 2]
  have t := mul_le_mul (m _ _ hu) (m _ _ hv)
    (add_nonneg (sq_nonneg _) hd) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have q := mul_nonneg hd (sq_nonneg (sinh u - sinh v))
  have k : (sinh u * sinh v + d)^2 ≤ (a^2 * sinh x * sinh y)^2 := by
    linarith only [q,t]
  have hp : 0 ≤ a^2 * sinh x * sinh y :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sinh_nonneg_iff.mpr hx)) (sinh_nonneg_iff.mpr hy)
  exact le_trans (le_abs_self _) ((sq_le_sq.mp k).trans_eq (abs_of_nonneg hp))

theorem midpoint {a u v x y : ℝ} (ha : a^2 ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : cosh u ≤ a * cosh x) (hv : cosh v ≤ a * cosh y) :
    cosh ((u+v)/2)^2 ≤ a^2 * cosh ((x+y)/2)^2 := by
  have s := sinh_product ha hx hy hu hv
  have m := mul_le_mul hu hv (cosh_pos _).le ((cosh_pos _).le.trans hu)
  have eq (u v : ℝ) : 2 * cosh ((u+v)/2)^2 = 1 + cosh u * cosh v + sinh u * sinh v := by
    have h := cosh_two_mul ((u+v)/2)
    rw [show 2*((u+v)/2) = u+v by ring,cosh_add,sinh_sq] at h
    linarith only [h]
  linarith only [s,m,eq u v,congrArg (a^2 * ·) (eq x y)]

/-- The regular hexagon with the same perimeter P has interior half-angle
θ. The comparison with mean interior angle π − β gives the loss 3/4. -/
theorem capped_bound {β P p q h k θ : ℝ} (turn : 0 ≤ β) (per : p+q = P)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (left : cosh (h/6) ≤ sin (β/2) * cosh (p/6))
    (right : cosh (k/6) ≤ sin (β/2) * cosh (q/6))
    (pos : 0 ≤ θ) (regular : sin θ * cosh (P/12) = cos (π/6))
    (area : 2*θ ≤ π-β) :
    cosh ((h+k)/12)^2 ≤ cosh (P/12)^2 - 3/4 := by
  have t : sin θ ≤ cos (β/2) := by
    rw [← sin_pi_div_two_sub]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith only [turn,area,pos,pi_pos]
  have b := mul_le_mul_of_nonneg_right t (cosh_pos (P/12)).le
  rw [regular,cos_pi_div_six] at b
  have a := pow_le_pow_left₀ (by positivity) b 2
  have s := sin_sq_add_cos_sq (β/2)
  have m := midpoint (by linarith only [s,sq_nonneg (cos (β/2))] : sin (β/2)^2 ≤ 1)
    (show 0 ≤ p/6 by linarith only [hp]) (show 0 ≤ q/6 by linarith only [hq]) left right
  rw [show (h/6+k/6)/2 = (h+k)/12 by ring,
      show (p/6+q/6)/2 = P/12 by linarith only [per]] at m
  rw [div_pow,Real.sq_sqrt (by norm_num)] at a
  linarith only [m,a,congrArg (· * cosh (P/12)^2) s]

#print axioms capped_bound
end
end Klein.Short
