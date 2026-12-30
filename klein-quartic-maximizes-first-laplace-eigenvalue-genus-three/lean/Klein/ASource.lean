import AJacobian

/-! Weak traces on the two halves of a projected Fermi cylinder.
The same lifted surface energy controls both halves together. -/
namespace Klein.Core.Cylinder
open Real MeasureTheory Finset Source
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000

variable {L : ℝ}

theorem arc_pair {Z d F : ℝ → ℝ} (hL : 0 < L)
    (iz : Integrable Z (arc L)) (id : Integrable d (arc L)) (iF : Integrable F (arc L))
    (h : ∀ᵐ s ∂arc L, 2 * Z s ^ 2 + d s ^ 2 ≤ F s) :
    2*(∫ s, Z s ∂arc L)^2 + (∫ s, d s ∂arc L)^2 ≤ L * ∫ s, F s ∂arc L := by
  let a := ∫ s, Z s ∂arc L
  let b := ∫ s, d s ∂arc L
  have k := integral_mono_ae ((iz.const_mul (4*L*a)).add (id.const_mul (2*L*b)))
    ((iF.const_mul (L^2)).add ((arc_int L).const_mul (2*a^2+b^2))) (by
      filter_upwards [h] with s hs
      change 4*L*a * Z s + 2*L*b*d s ≤ L^2 * F s + (2*a^2+b^2)*1
      linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg L),
        sq_nonneg (L*Z s-a), sq_nonneg (L*d s-b)])
  simp only [Pi.add_apply] at k
  rw [integral_add (iz.const_mul _) (id.const_mul _),
    integral_add (iF.const_mul _) ((arc_int L).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    arc_mass hL] at k
  unfold a b at k
  apply le_of_mul_le_mul_left _ hL
  linarith only [k]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Lift L μ} {f : Ω → ℝ} {m : ℝ}

/-- One-dimensional weak traces of Z on a family of parallel curves.
For almost every r the two functions z and d are the potential and
its outward derivative; f is the full surface energy density. -/
structure WeakTrace (u : Lift L μ) (f : Ω → ℝ) (m : ℝ) (σ : ℝ → ℝ) where
  z : ℝ → ℝ → ℝ
  d : ℝ → ℝ → ℝ
  normal : ∀ᵐ r ∂volume.restrict I, Integrable (z r) (arc L) ∧ Integrable (d r) (arc L) ∧
    Integrable (fun s => f (u.proj (point s (σ r)))) (arc L) ∧
    ∀ᵐ s ∂arc L, 2 * z r s ^ 2 + d r s ^ 2 ≤ f (u.proj (point s (σ r)))
  weak : ∀ φ ψ : ℝ → ℝ, Continuous φ → Continuous ψ →
    (∀ r, HasDerivAt φ (ψ r) r) → φ w = 0 →
    let J := fun r => -(ψ r * (∫ s, z r s ∂arc L) + φ r * (∫ s, d r s ∂arc L))
    IntegrableOn J I ∧ (∫ r in I, J r) = φ 0*m

def WeakTrace.half {σ : ℝ → ℝ} (v : WeakTrace u f m σ) (hL : 0 < L)
    (i : IntegrableOn (fun r => weighted (u.circle f) (σ r)) I) : Half m where
  A := fun r => ∫ s, v.z r s ∂arc L
  B := fun r => ∫ s, v.d r s ∂arc L
  H := fun r => L * weighted (u.circle f) (σ r)
  iH := i.const_mul L
  weak := v.weak
  slices := by
    filter_upwards [v.normal] with r hr
    obtain ⟨iz, id, iF, h⟩ := hr
    have cap := arc_pair hL iz id iF h
    apply cap.trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply le_mul_of_one_le_left _ (one_le_cosh _)
    exact integral_nonneg_of_ae (h.mono (fun s hs => le_trans (by positivity) hs))

def trace {x : Box.Point} (ref : Box.Reference L x)
    (lifts : ℕ → Lift L μ) (i : Integrable f μ) (pos : ∀ p, 0 ≤ f p)
    (mass : ℕ → ℝ) (source : ∑ j ∈ range 21, mass j = ∫ p, f p ∂μ)
    (up : ∀ j ∈ range 21, WeakTrace (lifts j) f (mass j) (fun r => r))
    (down : ∀ j ∈ range 21, WeakTrace (lifts j) f (mass j) (fun r => -r)) :
    Trace L (∫ p, f p ∂μ) := by
  have hL : 0 < L := by linarith only [ref.bounds.1]
  have a (j : ℕ) : IntegrableOn (weighted ((lifts j).circle f)) I := by
    rw [I, ← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num [w] : (0:ℝ) ≤ w)]
    apply ((lifts j).slices ref i pos).regular.mono_set
    rw [Set.uIcc_of_le (by norm_num [w] : (0:ℝ) ≤ w),
      Set.uIcc_of_le (by norm_num : (-1.48:ℝ) ≤ 1.48)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have b (j : ℕ) : IntegrableOn (fun r => weighted ((lifts j).circle f) (-r)) I := by
    rw [I, ← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num [w] : (0:ℝ) ≤ w)]
    have v : IntervalIntegrable (weighted ((lifts j).circle f)) volume (-w) 0 :=
      ((lifts j).slices ref i pos).regular.mono_set (by
        rw [Set.uIcc_of_le (by norm_num [w] : -w ≤ 0),
          Set.uIcc_of_le (by norm_num : (-1.48:ℝ) ≤ 1.48)]
        exact Set.Icc_subset_Icc le_rfl (by norm_num))
    simpa using IntervalIntegrable.iff_comp_neg.mp v.symm
  exact {
    m := mass
    source := source
    lengths := by linarith only [ref.bounds.2]
    plus := fun j hj => (up j hj).half hL (a j)
    minus := fun j hj => (down j hj).half hL (b j)
    embedded := fun j hj => halves ((lifts j).slices ref i pos) hL.le
      ((up j hj).half hL (a j)) ((down j hj).half hL (b j))
      (Filter.Eventually.of_forall (fun _ => le_rfl))
      (Filter.Eventually.of_forall (fun _ => le_rfl))
  }

#print axioms trace
end
end Klein.Core.Cylinder
