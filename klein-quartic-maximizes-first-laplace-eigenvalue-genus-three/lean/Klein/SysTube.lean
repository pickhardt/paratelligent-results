import SysRayleigh
namespace Klein.Sys
open Real MeasureTheory
set_option maxHeartbeats 2000000

/-- Sheet indices in the projected cylinder and the unsigned normal
distance on each sheet. Multiplicity is retained. -/
structure Cover (X : Type) where
  sheets : X → Finset ℕ
  radius : X → ℕ → ℝ
  radial : ∀ x i, i ∈ sheets x → radius x i ∈ Set.Icc (0:ℝ) R

noncomputable def Cover.push {X : Type} (c : Cover X) (f : ℝ → ℝ) (x : X) :=
  ∑ i ∈ c.sheets x, f (c.radius x i)

noncomputable def Cover.count {X : Type} (c : Cover X) (x : X) : ℝ :=
  (c.sheets x).card

/-- Geometric and spectral inputs for the positive Neumann mode, its
weak extension and the area formula. The Poincaré inequality uses area
8π. The projected function and its moments are given by actual sums
and integrals, including at points with multiple preimages. -/
structure Identities (X : Type) [MeasurableSpace X] (lam ell : ℝ) where
  μ : Measure X
  c : Cover X
  lengthPos : 0 < ell
  ξ : ℝ
  positive : 0 < ξ
  neumann : Neumann ξ
  y : ℝ → ℝ
  a : ℝ
  ap : 0 < a
  boundary : y R = -a
  decreasing : AntitoneOn y (Set.Icc 0 R)
  cont : Continuous y
  project : ∀ f : ℝ → ℝ, Continuous f →
    Integrable (c.push f) μ ∧
    (∫ x, c.push f x ∂μ) = 2 * ell * (∫ r in (0:ℝ)..R, f r * cosh r)
  countInt : Integrable (fun x => c.push (fun r => y r + a) x * c.count x) μ
  squareInt : Integrable (fun x => (c.push (fun r => y r + a) x)^2) μ
  E : ℝ
  energyPos : 0 ≤ E
  /-- The weighted normal derivative of the Neumann mode. -/
  flux : ℝ → ℝ
  mode : ∀ r ∈ Set.Icc (0:ℝ) R, HasDerivAt y (flux r / cosh r) r
  fluxCont : Continuous flux
  left : flux 0 = 0
  right : flux R = 0
  ode : ∀ r ∈ Set.Icc (0:ℝ) R, HasDerivAt flux (-ξ * (y r * cosh r)) r
  /-- The angular average of the projected test pulled back to the two
  banks of the cylinder, and its radial derivative. -/
  avg : ℝ → ℝ
  slope : ℝ → ℝ
  avgCont : Continuous avg
  slopeCont : Continuous slope
  davg : ∀ r ∈ Set.Icc (0:ℝ) R, HasDerivAt avg (slope r) r
  pairing : ∀ f : ℝ → ℝ, Continuous f →
    (∫ x, c.push (fun r => y r + a) x * c.push f x ∂μ) =
      2 * ell * (∫ r in (0:ℝ)..R, avg r * (f r * cosh r))
  transfer : E = 2 * ell * (∫ r in (0:ℝ)..R, deriv y r * cosh r * slope r)
  poincare : lam * ((∫ x, (c.push (fun r => y r + a) x)^2 ∂μ) -
    (∫ x, c.push (fun r => y r + a) x ∂μ)^2 / (8*π)) ≤ E

def Tube (lam ell : ℝ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X), Nonempty (Identities X lam ell)

variable {X : Type} [MeasurableSpace X] {lam ell : ℝ}
noncomputable def Identities.F (t : Identities X lam ell) :=
  t.c.push (fun r => t.y r + t.a)

/-- Integrating the one-dimensional eigenvalue equation against 1. -/
theorem Identities.meanZero (t : Identities X lam ell) :
    (∫ r in (0:ℝ)..R, t.y r * cosh r) = 0 := by
  have h : (∫ r in (0:ℝ)..R, -t.ξ * (t.y r * cosh r)) = t.flux R - t.flux 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r hr
      rw [Set.uIcc_of_le (by norm_num [R] : 0 ≤ R)] at hr
      exact t.ode r hr
    exact (continuous_const.mul (t.cont.mul continuous_cosh)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,t.left,t.right,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr t.positive.ne')

/-- Integration by parts against the radial average. Both Neumann
boundary terms vanish, including the outer end of the zero extension. -/
theorem Identities.weak (t : Identities X lam ell) :
    t.E = ∫ x, t.c.push (fun r => t.y r + t.a) x * t.c.push (fun r => t.ξ * t.y r) x ∂t.μ := by
  let g := fun r => t.flux r * t.slope r
  let f := fun r => t.avg r * (t.ξ * t.y r * cosh r)
  have hg : Continuous g := t.fluxCont.mul t.slopeCont
  have hf : Continuous f := t.avgCont.mul ((continuous_const.mul t.cont).mul continuous_cosh)
  have h : (∫ r in (0:ℝ)..R, g r - f r) =
      t.flux R * t.avg R - t.flux 0 * t.avg 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => t.flux r * t.avg r)
    · intro r hr
      rw [Set.uIcc_of_le (by norm_num [R] : 0 ≤ R)] at hr
      convert (t.ode r hr).mul (t.davg r hr) using 1
      unfold g f
      ring
    exact (hg.sub hf).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    t.left,t.right,zero_mul,zero_mul,sub_zero] at h
  have d : (∫ r in (0:ℝ)..R, deriv t.y r * cosh r * t.slope r) = ∫ r in (0:ℝ)..R, g r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le (by norm_num [R] : 0 ≤ R)] at hr
    change deriv t.y r * cosh r * t.slope r = t.flux r * t.slope r
    rw [(t.mode r hr).deriv,div_mul_cancel₀ _ (cosh_pos r).ne']
  rw [t.transfer,d,t.pairing _ (continuous_const.mul t.cont)]
  exact congrArg (fun z => 2 * ell * z) (sub_eq_zero.mp h)

theorem projected (t : Identities X lam ell) :
    (∫ x, t.F x ∂t.μ) = 2 * ell * (t.a * sinh R) := by
  have h := (t.project (fun r => t.y r + t.a) (t.cont.add continuous_const)).2
  have integral : (∫ r in (0:ℝ)..R, cosh r) = sinh R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_sinh r)
      (continuous_cosh.intervalIntegrable _ _),sinh_zero,sub_zero]
  simp only [add_mul] at h
  rw [intervalIntegral.integral_add ((t.cont.mul continuous_cosh).intervalIntegrable _ _)
    ((continuous_const.mul continuous_cosh).intervalIntegrable _ _),t.meanZero,
    intervalIntegral.integral_const_mul,integral,zero_add] at h
  exact h

theorem overlap (t : Identities X lam ell) :
    (∫ x, t.F x ∂t.μ) ≤ (∫ x, t.F x * t.c.count x ∂t.μ) := by
  apply integral_mono (t.project _ (t.cont.add continuous_const)).1 t.countInt
  intro x
  change t.F x ≤ t.F x * t.c.count x
  by_cases e : t.c.sheets x = ∅
  · simp [Identities.F,Cover.push,e]
  have count : 1 ≤ t.c.count x := by
    unfold Cover.count
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
  have pos : 0 ≤ t.F x := by
    apply Finset.sum_nonneg
    intro i hi
    have r := t.c.radial x i hi
    have y := t.decreasing r (Set.right_mem_Icc.mpr (by norm_num [R])) r.2
    change 0 ≤ t.y (t.c.radius x i) + t.a
    linarith only [t.boundary,y]
  exact le_mul_of_one_le_right pos count

/-- Test the weak equation against the projected function. Expanding the
finite sum commutes with multiplication by ξ and exposes the count term. -/
theorem energyIdentity (t : Identities X lam ell) :
    t.E = t.ξ * ((∫ x, (t.F x)^2 ∂t.μ) -
      t.a * (∫ x, t.F x * t.c.count x ∂t.μ)) := by
  have point (x : X) :
      t.c.push (fun r => t.ξ * t.y r) x = t.ξ * (t.F x - t.a * t.c.count x) := by
    simp only [Identities.F,Cover.push,Cover.count,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    ring
  have e : (fun x => t.c.push (fun r => t.y r + t.a) x * t.c.push (fun r => t.ξ * t.y r) x) =
      (fun x => t.ξ * (t.F x ^ 2 - t.a * (t.F x * t.c.count x))) := by
    funext x
    rw [point]
    unfold Identities.F
    ring
  rw [t.weak,e,integral_const_mul]
  unfold Identities.F
  rw [integral_sub t.squareInt (t.countInt.const_mul t.a),
    integral_const_mul]

private theorem compare {ξ a E P S N : ℝ} (pos : 0 < ξ) (ap : 0 < a)
    (less : ξ < lam) (ep : 0 ≤ E) (weak : E = ξ * (S - a*N))
    (poincare : lam * (S - P^2 / (8*π)) ≤ E) (ov : P ≤ N) :
    a*P ≤ P^2 / (8*π) := by
  have d : 0 ≤ S - a*N := nonneg_of_mul_nonneg_right (weak ▸ ep) pos
  have b := mul_le_mul_of_nonneg_right less.le d
  have h : S - P^2 / (8*π) ≤ S - a*N :=
    le_of_mul_le_mul_left (poincare.trans (weak.le.trans b)) (pos.trans less)
  linarith only [h,mul_le_mul_of_nonneg_left ov ap.le]

theorem systole (t : Identities X lam ell) (gap : G ≤ lam) : 3.92932 < ell := by
  have m := compare t.positive t.ap (below t.neumann gap) t.energyPos (energyIdentity t) t.poincare (overlap t)
  change t.a * (∫ x, t.F x ∂t.μ) ≤ (∫ x, t.F x ∂t.μ)^2 / (8*π) at m
  have rp : 0 < sinh R := by linarith only [bounds.1]
  have fp : 0 < (∫ x, t.F x ∂t.μ) := by
    rw [projected t]
    exact mul_pos (mul_pos (by norm_num) t.lengthPos) (mul_pos t.ap rp)
  have b : t.a * (8*π) ≤ (∫ x, t.F x ∂t.μ) := by
    apply le_of_mul_le_mul_right _ fp
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*π)).mp m]
  rw [projected t] at b
  have area : 4*π ≤ ell * sinh R := by
    apply le_of_mul_le_mul_left _ t.ap
    linarith only [b]
  exact lt_of_mul_lt_mul_right (Sys.volume.trans_le area) rp.le

theorem lower {lam l : ℕ → ℝ} (t : Tube (lam 0) (l 0)) (sorted : Monotone l)
    (gap : G ≤ lam 0) : ∀ i, 3.92932 < l i := by
  obtain ⟨X,ms,⟨u⟩⟩ := t
  exact fun i => (systole u gap).trans_le (sorted (Nat.zero_le i))

#print axioms lower
end Klein.Sys
