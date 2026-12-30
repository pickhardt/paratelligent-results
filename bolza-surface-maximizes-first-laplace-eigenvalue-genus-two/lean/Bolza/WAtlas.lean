import NineteenMeasure
import WRaw
import WNearby
import WCenterPoly
import WCutoffLens

/-! # A uniform estimate in centered charts -/
namespace Bolza.Quasi.Weight
open MeasureTheory Metric Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X} {a : X → ℂ → ℂ}

abbrev A (ν : Measure X) := Surface.area ν

def AnalyticSection (p : X → ℂ → X) (a : X → ℂ → ℂ) (v : X → ℂ) : Prop :=
  ∀ x, ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedBall 0 diskRadius) ∧
    v x = star (H 0) ∧
    ∀ z ∈ ball (0:ℂ) diskRadius, v (p x z) = express (a x z) z (H z)

def Regular (d : Operator (A ν)) (p : X → ℂ → X) (a : X → ℂ → ℂ) : Prop :=
  ∀ u ∈ d.harmonic, ∃ v : X → ℂ, (u : X → ℂ) =ᵐ[A ν] v ∧ AnalyticSection p a v

def LocalPolynomial (P : ℂ → ℂ) : Prop :=
  ∃ (b r c : ℂ) (k : Fin 3), ‖b‖^2 ≤ 0.17 ∧ ‖r‖ = 1 ∧ ‖c‖ = 1 ∧
    P = fun z => c * QCenter.localQ b r k.val z

theorem LocalPolynomial.analytic {P : ℂ → ℂ} (h : LocalPolynomial P) :
    AnalyticOnNhd ℂ P (closedBall 0 diskRadius) := by
  obtain ⟨b,r,c,k,hb,hr,_,rfl⟩ := h
  exact fun z hz => analyticAt_const.fun_mul (QCenter.localQ_analytic hb hr k.val z hz)

def Nearby (p : X → ℂ → X) (a : X → ℂ → ℂ) (raw : L (A ν)) : Prop :=
  ∀ᵐ x ∂A ν, ∃ P : ℂ → ℂ, LocalPolynomial P ∧ raw x = star (P 0) ∧
    ∀ᵐ z ∂volume.restrict (ball (0:ℂ) diskRadius),
      Aligned (express (a x z) z (P z)) (raw (p x z))

theorem nearest {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E]
    (d : Lowering E F) (u v : E) :
    ‖d.project u - u‖ ≤ ‖u - d.project v‖ := by
  rw [norm_sub_rev]
  change ‖u - (d.harmonic.orthogonalProjection u : E)‖ ≤ _
  rw [Submodule.orthogonalProjection_minimal]
  exact ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩
    (⟨d.project v,d.project_mem v⟩ : d.harmonic)

variable {d : Operator (A ν)} {raw : L (A ν)}

omit [TopologicalSpace X] in
theorem Blend.sharp (f : Blend d raw) (vol : (A ν).real Set.univ = 4*Real.pi) :
    ‖d.project raw - raw‖ ≤ budget := by
  have h := dist_triangle raw f.smooth (d.project f.smooth)
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev raw f.smooth] at h
  exact (nearest d raw f.smooth).trans (h.trans ((add_le_add (f.difference vol)
    ((d.error _ _ f.weak).trans (mul_le_mul_of_nonneg_left (f.defect vol) (Real.sqrt_nonneg _)))).trans room))

theorem disk_error (charts : ∀ x, Disk.Chart ν (p x))
    (inj : ∀ x, Set.InjOn (p x) (Disk.patch 0.41))
    (unit : ∀ x z, ‖a x z‖ = 1) (reg : Regular d p a)
    (near : Nearby p a raw) (f : Blend d raw) :
    ∀ᵐ x ∂A ν, ‖d.project raw x - raw x‖ ≤ diskConstant * (budget + δ) := by
  let v := d.project raw - raw
  obtain ⟨h,rep,loc⟩ := reg _ (d.project_mem raw)
  have sub : ∀ᵐ y ∂A ν, v y = h y - raw y := by
    filter_upwards [rep,Lp.coeFn_sub (d.project raw) raw] with y e k
    exact k.trans (congrArg (· - raw y) e)
  filter_upwards [near,rep] with x k hx
  obtain ⟨P,poly,e,side⟩ := k
  obtain ⟨H,an,h₀,hval⟩ := loc x
  rw [hx,h₀,e,← star_sub,norm_star]
  have ha : AnalyticOnNhd ℂ (fun z => H z - P z) (closedBall 0 diskRadius) :=
    fun z hz => (an z hz).fun_sub (poly.analytic z hz)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (f.sharp (Surface.area_volume ν)) le_rfl) diskConstant_bounds.1)
  apply (charts x).projected_eval (inj x) (Surface.area_volume ν) v ha
  filter_upwards [side,(charts x).disk_ae (inj x) sub,ae_restrict_mem measurableSet_ball] with z h₁ h₂ hz
  rw [← express_sub (a x z) z (H z) (P z) (unit _ _), h₂,hval _ hz]
  have t := dist_triangle (express (a x z) z (H z)) (raw (p x z)) (express (a x z) z (P z))
  simp only [dist_eq_norm] at t
  exact t.trans (add_le_add le_rfl h₁.close)

#print axioms nearest
#print axioms Blend.sharp
#print axioms disk_error
end
end Bolza.Quasi.Weight
