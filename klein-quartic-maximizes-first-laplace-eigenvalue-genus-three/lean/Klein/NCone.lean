import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The divergence theorem on a cone
A curve `v ↦ (a v,b v)` for `0 ≤ v ≤ 1` and the origin span a region, the image of the unit
square under `(r,v) ↦ (r a v,r b v)`. In these coordinates the divergence of a field is a
difference of two derivatives, in which the derivatives of `a` and `b` cancel. So the
theorem follows from the fundamental theorem of calculus, and the curve need only be once
continuously differentiable. -/
namespace Klein.Cone
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1600000

def Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
theorem Q_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc

theorem unit_Icc (f : ℝ → ℝ) : (∫ x in (0:ℝ)..1, f x) = ∫ x in Icc (0:ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

theorem fubini {f : ℝ × ℝ → ℝ} (c : ContinuousOn f Q) :
    (∫ p in Q, f p) = ∫ r in (0:ℝ)..1, ∫ v in (0:ℝ)..1, f (r,v) := by
  have i : IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) := c.integrableOn_compact Q_compact
  simp only [unit_Icc]
  exact setIntegral_prod f i

theorem fubini' {f : ℝ × ℝ → ℝ} (c : ContinuousOn f Q) :
    (∫ p in Q, f p) = ∫ v in (0:ℝ)..1, ∫ r in (0:ℝ)..1, f (r,v) := by
  have i : IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (volume.prod volume) := c.integrableOn_compact Q_compact
  rw [fubini c]
  simp only [unit_Icc]
  rw [IntegrableOn,←Measure.prod_restrict] at i
  exact integral_integral_swap (f:=fun r v => f (r,v)) i

/-- A curve with continuous velocity. -/
structure Curve (a b a' b' : ℝ → ℝ) : Prop where
  da : ∀ v ∈ Icc (0:ℝ) 1, HasDerivAt a (a' v) v
  db : ∀ v ∈ Icc (0:ℝ) 1, HasDerivAt b (b' v) v
  ca : ContinuousOn a' (Icc 0 1)
  cb : ContinuousOn b' (Icc 0 1)

def P (a b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1*a p.2,p.1*b p.2)

/-- A field with continuous derivative on a set. -/
structure Field (D : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) (dG : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) : Prop where
  deriv : ∀ p ∈ D, HasFDerivAt G (dG p) p
  cont : ContinuousOn dG D

theorem split (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) : L (a,b) = a*L (1,0)+b*L (0,1) := by
  have : ((a,b) : ℝ × ℝ) = a • (1,0)+b • (0,1) := by simp
  rw [this,map_add,map_smul,map_smul]; rfl

variable {a b a' b' : ℝ → ℝ} {D : Set (ℝ × ℝ)} {G H : ℝ × ℝ → ℝ} {dG dH : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}

theorem flux (c : Curve a b a' b') (m : MapsTo (P a b) Q D) (g : Field D G dG) (h : Field D H dH) :
    (∫ p in Q, p.1*(dG (P a b p) (1,0)+dH (P a b p) (0,1))*(a p.2*b' p.2-a' p.2*b p.2)) =
      (∫ v in (0:ℝ)..1, (G (a v,b v)*b' v-H (a v,b v)*a' v))
        -(∫ r in (0:ℝ)..1, (G (P a b (r,1))*b 1-H (P a b (r,1))*a 1))
        +∫ r in (0:ℝ)..1, (G (P a b (r,0))*b 0-H (P a b (r,0))*a 0) := by
  have s2 : MapsTo (Prod.snd : ℝ × ℝ → ℝ) Q (Icc 0 1) := fun p hp => hp.2
  have ac : ContinuousOn (fun p : ℝ × ℝ => a p.2) Q := (HasDerivAt.continuousOn c.da).comp continuousOn_snd s2
  have bc : ContinuousOn (fun p : ℝ × ℝ => b p.2) Q := (HasDerivAt.continuousOn c.db).comp continuousOn_snd s2
  have ac' : ContinuousOn (fun p : ℝ × ℝ => a' p.2) Q := c.ca.comp continuousOn_snd s2
  have bc' : ContinuousOn (fun p : ℝ × ℝ => b' p.2) Q := c.cb.comp continuousOn_snd s2
  have r1 : ContinuousOn (fun p : ℝ × ℝ => p.1) Q := continuousOn_fst
  have Pc : ContinuousOn (P a b) Q := (r1.mul ac).prodMk (r1.mul bc)
  have Gc : ContinuousOn (fun p => G (P a b p)) Q := ContinuousOn.comp (fun p hp => (g.deriv p hp).continuousAt.continuousWithinAt) Pc m
  have Hc : ContinuousOn (fun p => H (P a b p)) Q := ContinuousOn.comp (fun p hp => (h.deriv p hp).continuousAt.continuousWithinAt) Pc m
  have G1 (w : ℝ × ℝ) : ContinuousOn (fun p => dG (P a b p) w) Q := (g.cont.comp Pc m).clm_apply continuousOn_const
  have H1 (w : ℝ × ℝ) : ContinuousOn (fun p => dH (P a b p) w) Q := (h.cont.comp Pc m).clm_apply continuousOn_const
  -- the derivatives in `r` and in `v`
  let f1 (p : ℝ × ℝ) := (G (P a b p)*b' p.2-H (P a b p)*a' p.2)+p.1*((a p.2*dG (P a b p) (1,0)+b p.2*dG (P a b p) (0,1))*b' p.2-(a p.2*dH (P a b p) (1,0)+b p.2*dH (P a b p) (0,1))*a' p.2)
  let f2 (p : ℝ × ℝ) := ((p.1*a' p.2)*dG (P a b p) (1,0)+(p.1*b' p.2)*dG (P a b p) (0,1))*b p.2+G (P a b p)*b' p.2-(((p.1*a' p.2)*dH (P a b p) (1,0)+(p.1*b' p.2)*dH (P a b p) (0,1))*a p.2+H (P a b p)*a' p.2)
  have c1 : ContinuousOn f1 Q := ((Gc.mul bc').sub (Hc.mul ac')).add (r1.mul ((((ac.mul (G1 _)).add (bc.mul (G1 _))).mul bc').sub (((ac.mul (H1 _)).add (bc.mul (H1 _))).mul ac')))
  have c2 : ContinuousOn f2 Q := (((((r1.mul ac').mul (G1 _)).add ((r1.mul bc').mul (G1 _))).mul bc).add (Gc.mul bc')).sub ((((r1.mul ac').mul (H1 _)).add ((r1.mul bc').mul (H1 _))).mul ac |>.add (Hc.mul ac'))
  have e : (∫ p in Q, p.1*(dG (P a b p) (1,0)+dH (P a b p) (0,1))*(a p.2*b' p.2-a' p.2*b p.2)) = (∫ p in Q, f1 p)-∫ p in Q, f2 p := by
    rw [←integral_sub (c1.integrableOn_compact Q_compact) (c2.integrableOn_compact Q_compact)]
    exact integral_congr_ae (.of_forall fun p => by simp only [f1,f2]; ring)
  have row {f : ℝ × ℝ → ℝ} (cf : ContinuousOn f Q) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : IntervalIntegrable (fun r => f (r,v)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
    exact cf.comp (by fun_prop : Continuous fun r : ℝ => (r,v)).continuousOn fun r hr => ⟨hr,hv⟩
  have col {f : ℝ × ℝ → ℝ} (cf : ContinuousOn f Q) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : IntervalIntegrable (fun v => f (r,v)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
    exact cf.comp (by fun_prop : Continuous fun v : ℝ => (r,v)).continuousOn fun v hv => ⟨hr,hv⟩
  have I1 : (∫ p in Q, f1 p) = ∫ v in (0:ℝ)..1, (G (a v,b v)*b' v-H (a v,b v)*a' v) := by
    rw [fubini' c1]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le zero_le_one] at hv
    have d (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun r => r*(G (P a b (r,v))*b' v-H (P a b (r,v))*a' v)) (f1 (r,v)) r := by
      rw [uIcc_of_le zero_le_one] at hr
      have k : HasDerivAt (fun r => P a b (r,v)) (a v,b v) r := by
        have := ((hasDerivAt_id r).mul_const (a v)).prodMk ((hasDerivAt_id r).mul_const (b v))
        simpa [P] using this
      have q := m (show (r,v) ∈ Q from ⟨hr,hv⟩)
      have u1 := ((g.deriv _ q).comp_hasDerivAt r k).mul_const (b' v)
      have u2 := ((h.deriv _ q).comp_hasDerivAt r k).mul_const (a' v)
      refine ((hasDerivAt_id r).mul (u1.sub u2)).congr_deriv ?_
      rw [split (dG _),split (dH _)]; simp only [f1,id,Function.comp_apply]; ring
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt d (row c1 hv)).trans ?_
    simp [P]
  have I2 : (∫ p in Q, f2 p) = (∫ r in (0:ℝ)..1, (G (P a b (r,1))*b 1-H (P a b (r,1))*a 1))-∫ r in (0:ℝ)..1, (G (P a b (r,0))*b 0-H (P a b (r,0))*a 0) := by
    have t0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have t1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    have w : ContinuousOn (fun p : ℝ × ℝ => G (P a b p)*b p.2-H (P a b p)*a p.2) Q := (Gc.mul bc).sub (Hc.mul ac)
    rw [fubini c2,←intervalIntegral.integral_sub (row w t1) (row w t0)]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le zero_le_one] at hr
    have d (v : ℝ) (hv : v ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun v => G (P a b (r,v))*b v-H (P a b (r,v))*a v) (f2 (r,v)) v := by
      rw [uIcc_of_le zero_le_one] at hv
      have k : HasDerivAt (fun v => P a b (r,v)) (r*a' v,r*b' v) v := ((c.da v hv).const_mul r).prodMk ((c.db v hv).const_mul r)
      have q := m (show (r,v) ∈ Q from ⟨hr,hv⟩)
      have u1 := ((g.deriv _ q).comp_hasDerivAt v k).mul (c.db v hv)
      have u2 := ((h.deriv _ q).comp_hasDerivAt v k).mul (c.da v hv)
      refine (u1.sub u2).congr_deriv ?_
      rw [split (dG _),split (dH _)]; simp only [f2,Function.comp_apply]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt d (col c2 hr)
  rw [e,I1,I2]; ring

/-- The cone without its vertex, as an integral over the square. -/
theorem area (c : Curve a b a' b') (pos : ∀ v ∈ Icc (0:ℝ) 1, 0 < a v*b' v-a' v*b v)
    (inj : InjOn (P a b) (Ioc 0 1 ×ˢ Icc 0 1)) (F : ℝ × ℝ → ℝ) :
    (∫ y in P a b '' (Ioc 0 1 ×ˢ Icc 0 1), F y) = ∫ p in Q, p.1*F (P a b p)*(a p.2*b' p.2-a' p.2*b p.2) := by
  let L (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) !![a p.2,p.1*a' p.2;b p.2,p.1*b' p.2])
  have dL (p : ℝ × ℝ) (hp : p ∈ Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) : HasFDerivAt (P a b) (L p) p := by
    have d1 := hasFDerivAt_fst (𝕜:=ℝ) (p:=p) |>.mul ((c.da _ hp.2).comp_hasFDerivAt p hasFDerivAt_snd)
    have d2 := hasFDerivAt_fst (𝕜:=ℝ) (p:=p) |>.mul ((c.db _ hp.2).comp_hasFDerivAt p hasFDerivAt_snd)
    simp only [L]
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    refine HasFDerivAt.prodMk (d1.congr_fderiv ?_) (d2.congr_fderiv ?_) <;>
    · apply ContinuousLinearMap.ext; intro v; simp; ring
  have ms : MeasurableSet (Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := measurableSet_Ioc.prod measurableSet_Icc
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by rw [Measure.volume_eq_prod]; infer_instance
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ms (fun p hp => (dL p hp).hasFDerivWithinAt) inj]
  have ae : (Ioc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Q := by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc (ae_eq_refl _)
  rw [setIntegral_congr_set ae.symm]
  refine setIntegral_congr_fun ms fun p hp => ?_
  have e : (L p).det = p.1*(a p.2*b' p.2-a' p.2*b p.2) := by
    simp only [L]; rw [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]; ring
  simp only [smul_eq_mul]
  rw [e,abs_of_pos (mul_pos hp.1.1 (pos _ hp.2))]; ring

#print axioms flux
#print axioms area
end
end Klein.Cone
