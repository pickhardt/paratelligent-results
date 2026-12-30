import PeriodNormRegular
import Mathlib.Tactic.FieldSimp

/-! Two affine descriptions of the compact family.

The two charts cover the curve even after restricting each base
coordinate to the closed unit disk. A bound for the right side of the
equation then bounds the other coordinate uniformly over compact sets. -/
namespace Bolza.PC.Parameters
noncomputable section
open Set Metric
set_option maxHeartbeats 900000
variable (a : Parameters)

def reciprocalFamily (z u : ℂ) :=
  u - u^5 + z*(a.b*u^3 + (a.c*u^4 + a.e*u^6))

theorem reciprocalFamily_eq (z u : ℂ) (hu : u ≠ 0) :
    a.reciprocalFamily z u = u^6 * a.poly z u⁻¹ := by
  unfold reciprocalFamily poly
  field_simp
  ring

theorem to_reciprocal (z x y : ℂ) (hx : x ≠ 0) (e : y^2 = a.poly z x) :
    (y/x^3)^2 = a.reciprocalFamily z x⁻¹ := by
  rw [a.reciprocalFamily_eq z _ (inv_ne_zero hx),inv_inv,div_pow,e]
  field_simp
  left; ring

theorem from_reciprocal (z u v : ℂ) (hu : u ≠ 0) (e : v^2 = a.reciprocalFamily z u) :
    (v/u^3)^2 = a.poly z u⁻¹ := by
  rw [div_pow,e,a.reciprocalFamily_eq z u hu]
  field_simp
  ring

variable {B : Type} [TopologicalSpace B]

def locus (p : ℂ → ℂ → ℂ) (param : B → ℂ) : Set (B × ℂ × ℂ) :=
  {q | q.2.2 ^ 2 = p (param q.1) q.2.1}

def piece (p : ℂ → ℂ → ℂ) (param : B → ℂ) (K : Set B) : Set (B × ℂ × ℂ) :=
  {q | q.1 ∈ K ∧ ‖q.2.1‖ ≤ 1 ∧ q ∈ locus p param}

theorem compact_piece {p : ℂ → ℂ → ℂ} (cp : Continuous (Function.uncurry p))
    {param : B → ℂ} (hp : Continuous param) {K : Set B} (hK : IsCompact K) :
    IsCompact (piece p param K) := by
  have cf : Continuous (fun q : B × ℂ => p (param q.1) q.2) :=
    cp.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0:ℂ) 1)).exists_bound_of_continuousOn
    cf.continuousOn
  have cl : IsClosed (locus p param) :=
    isClosed_eq ((continuous_snd.comp continuous_snd).pow 2)
      (cf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have bound (q : B × ℂ × ℂ) (hq : q ∈ piece p param K) : ‖q.2.2‖ ≤ C+1 := by
    have h : ‖p (param q.1) q.2.1‖ ≤ C :=
      hC (q.1,q.2.1) ⟨hq.1,mem_closedBall_zero_iff.mpr hq.2.1⟩
    have eq : q.2.2^2 = p (param q.1) q.2.1 := hq.2.2
    rw [← eq,norm_pow] at h
    nlinarith [sq_nonneg (‖q.2.2‖ - 1)]
  have e : piece p param K =
      (K ×ˢ (closedBall (0:ℂ) 1 ×ˢ closedBall 0 (C+1))) ∩ locus p param := by
    ext q
    exact ⟨fun h => ⟨⟨h.1,mem_closedBall_zero_iff.mpr h.2.1,
      mem_closedBall_zero_iff.mpr (bound q h)⟩,h.2.2⟩,
      fun h => ⟨h.1.1,mem_closedBall_zero_iff.mp h.1.2.1,h.2⟩⟩
  rw [e]
  exact (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right cl

#print axioms compact_piece
end
end Bolza.PC.Parameters
