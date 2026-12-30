import Bolza
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
## Combining the spectral crossing equations

The measures are allowed infinite total mass. We require integrability only on the
first forty basis functions used by the certificates. This ensures that the
finite linear combinations really do commute with integration. Positivity
uses only their almost-everywhere lower support bounds.
-/

namespace Bolza.Crossing
open MeasureTheory
noncomputable section

def eps (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

/-- The two genus-two crossing equations, with the atom at zero written
separately from the measure on positive eigenvalues. -/
structure Equations (F : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (d : ℝ) (μ ν : Measure ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ H i
  supportQ : ∀ᵐ x ∂μ, d ≤ x
  supportT : ∀ᵐ x ∂ν, d ≤ x
  intQ : ∀ i, i < 40 → Integrable (F i) μ
  intT : ∀ i, i < 40 → Integrable (F i) ν
  eqQ : ∀ i, i < 40 →
    F i 0 + (∫ x, F i x ∂μ) = (1 + (eps i : ℝ)/2) * H i
  eqT : ∀ i, i < 40 → (∫ x, F i x ∂ν) = (eps i : ℝ) * H i

/-- Twice the holomorphic coefficients, so every operation is integral. -/
def dualFrom (i : ℕ) : List ℤ → List ℤ → List ℤ
  | u :: q, v :: t => (-((2 + eps i)*u) - 2*eps i*v) :: dualFrom (i+1) q t
  | _, _ => []

def dual := dualFrom 0

variable {F : ℕ → ℝ → ℝ} {H : ℕ → ℝ} {d : ℝ} {μ ν : Measure ℝ}

theorem posOn_of_support (hs : ∀ᵐ x ∂μ, d ≤ x) :
    PosOn d (fun f => ∫ x, f x ∂μ) := by
  intro f hf
  exact integral_nonneg_of_ae (hs.mono fun x hx => hf x hx)

theorem Equations.posQ (e : Equations F H d μ ν) :
    PosOn d (fun f => ∫ x, f x ∂μ) :=
  posOn_of_support e.supportQ

theorem Equations.posT (e : Equations F H d μ ν) :
    PosOn d (fun f => ∫ x, f x ∂ν) :=
  posOn_of_support e.supportT

theorem hol_integral (q : List ℤ) (h : ∀ i, i < q.length → Integrable (F i) μ) :
    Integrable (fun x => hol q (fun i => F i x)) μ ∧
    (∫ x, hol q (fun i => F i x) ∂μ) = hol q (fun i => ∫ x, F i x ∂μ) := by
  induction q generalizing F with
  | nil => simp [hol]
  | cons u q ih =>
    obtain ⟨h₁, h₂⟩ := ih (F := fun i => F (i+1))
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    have h₀ := (h 0 (Nat.succ_pos _)).const_mul (u : ℝ)
    simp only [hol]
    refine ⟨h₀.add h₁, ?_⟩
    rw [integral_add h₀ h₁, integral_const_mul, h₂]

private theorem coefficient_step {u v z s : ℤ} {A B C Y : ℝ}
    (h : 2*z = -((2+s)*u) - 2*s*v)
    (hq : A + B = (1+(s:ℝ)/2)*Y) (ht : C = (s:ℝ)*Y) :
    u*A + u*B + v*C + z*Y = 0 := by
  have hc : 2*(z:ℝ) = -((2+(s:ℝ))*u) - 2*s*v := by exact_mod_cast h
  rw [← mul_add, hq, ht]
  linarith only [congrArg (fun r : ℝ => r*Y) hc]

private theorem Equations.dot (e : Equations F H d μ ν) (k : ℕ)
    (q t c : List ℤ) (hq : q.length = c.length) (ht : t.length = c.length)
    (hc : k + c.length ≤ 40) (hd : c.map (fun z => 2*z) = dualFrom k q t) :
    hol q (fun i => F (k+i) 0) +
    hol q (fun i => ∫ x, F (k+i) x ∂μ) +
    hol t (fun i => ∫ x, F (k+i) x ∂ν) +
    hol c (fun i => H (k+i)) = 0 := by
  induction c generalizing k q t with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hq ht
    simp [hq, ht, hol]
  | cons z c ih =>
    cases q with
    | nil => simp at hq
    | cons u q =>
      cases t with
      | nil => simp at ht
      | cons v t =>
        simp only [List.length_cons, Nat.succ.injEq] at hq ht hc
        simp only [List.map_cons, dualFrom, List.cons.injEq] at hd
        have hk : k < 40 := by omega
        have head := coefficient_step hd.1 (e.eqQ k hk) (e.eqT k hk)
        have tail := ih (k+1) q t hq ht (by omega) hd.2
        have index (i : ℕ) : k + (i+1) = k+1+i := by omega
        simp only [hol, Nat.add_zero]
        simp only [← index] at tail
        linarith only [head, tail]

/-- Each integrated certificate follows from the individual crossing equations
and four finite algebraic checks. -/
theorem Equations.identityAt (e : Equations F H d μ ν)
    {g : ℝ} {p r q t c : List ℤ} {m n a : ℤ}
    (hq : q.length = c.length) (ht : t.length = c.length) (hc : c.length ≤ 40)
    (pq : poly p m g = fun x => hol q (fun i => F i x))
    (pt : poly r n g = fun x => hol t (fun i => F i x))
    (pa : poly p m g 0 = (a:ℝ)) (hd : c.map (fun z => 2*z) = dual q t) :
    IdentityAt H (fun f => ∫ x, f x ∂μ) (fun f => ∫ x, f x ∂ν) g p r m n a c := by
  have iq := (hol_integral (F := F) (μ := μ) q
    (fun i hi => e.intQ i (by omega))).2
  have it := (hol_integral (F := F) (μ := ν) t
    (fun i hi => e.intT i (by omega))).2
  unfold IdentityAt
  rw [← pa, pq, pt]
  simp only [iq, it]
  simpa only [Nat.zero_add] using e.dot 0 q t c hq ht (by simpa) hd

#print axioms Equations.identityAt
#print axioms Equations.posQ
#print axioms Equations.posT

end
end Bolza.Crossing
