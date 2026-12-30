import WCompression

/-! # The isotropic second moment of the gradient energy -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

namespace Energy
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : Fin 3 → Lp ℂ 2 μ) (r : Fin 3 → Lp ℂ ⊤ μ)

def mag (x : X) := ∑ k, ‖g k x‖^2
def boost (i : Fin 3) (x : X) := (Real.sqrt (mag g x) : ℂ) * r i x

theorem nonneg (x : X) : 0 ≤ mag g x := by unfold mag; positivity

theorem boosted (i : Fin 3) (x : X) : ‖boost g r i x‖^2 = ‖r i x‖^2 * mag g x := by
  rw [boost,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (nonneg g x),mul_comm]

theorem law {f : Fin 3 → X ≃ᵐ X}
    (gr : ∀ i, ∀ᵐ x ∂μ, mag g (f i x) = mag g x)
    (wr : Weight.Law μ f (fun j x => r j x)) : Weight.Law μ f (boost g r) := by
  intro i
  filter_upwards [gr i,wr i] with x h e
  obtain ⟨a,ha,b⟩ := e
  refine ⟨a,ha,?_⟩
  intro j
  rw [boost,h,b j,mul_left_comm]
  fin_cases i <;> fin_cases j <;> simp [Weight.move,Weight.axes,boost]

theorem magInt (i : Fin 3)
    (a : X → ℂ) (ha : MemLp a ⊤ μ) :
    Integrable (fun x => ‖a x‖^2 * ‖g i x‖^2) μ := by
  have m : MemLp (fun x => a x * g i x) 2 μ := (Lp.memLp _).mul' ha
  simpa only [norm_mul,mul_pow] using m.norm.integrable_sq

theorem boostInt (i : Fin 3) : MemLp (boost g r i) 2 μ := by
  have hm : AEStronglyMeasurable (boost g r i) μ := by
    unfold boost mag
    simp only [Fin.sum_univ_three]
    have m (j : Fin 3) := (Lp.aestronglyMeasurable (g j)).norm.pow 2
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable (Real.continuous_sqrt.comp_aestronglyMeasurable
      (((m 0).add (m 1)).add (m 2)))).mul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [boosted,mag,Finset.mul_sum]
  exact integrable_finset_sum _ fun j _ => magInt g j _ (Lp.memLp _)

theorem power {f : Fin 3 → X ≃ᵐ X}
    (mp : ∀ i, MeasurePreserving (f i) μ μ)
    (z : Fin 3 → X → ℂ) (h : Weight.Law μ f z) (m : ∀ i, MemLp (z i) 2 μ)
    (d : Fin 3 → ℂ) :
    (∫ x, ‖∑ i, d i * z i x‖^2 ∂μ) =
      (∑ i, ‖d i‖^2) * ((∑ i, ∫ x, ‖z i x‖^2 ∂μ)/3) := by
  let e (i j : Fin 3) (x : X) := star (d i) * d j * (star (z i x) * z j x)
  have m' (i j : Fin 3) : Integrable (e i j) μ :=
    (show MemLp (fun x => star (z i x)) 2 μ from (m i).mono (continuous_star.comp_aestronglyMeasurable (m i).1)
      (ae_of_all _ fun _ => le_of_eq (norm_star _))).integrable_mul (m j) |>.const_mul _
  have p (x : X) : ((‖∑ i, d i * z i x‖^2:ℝ):ℂ) = ∑ i, ∑ j, e i j x := by
    rw [Complex.ofReal_pow,← Complex.conj_mul',← Complex.star_def,star_sum,Finset.sum_mul]
    simp only [Finset.mul_sum,star_mul',e]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [p]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => m' i j,
    Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ fun j _ => m' i j,Finset.sum_eq_single i]
  · unfold e
    rw [integral_const_mul,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow,
      h.uniform mp i,mul_div_cancel_left₀ _ (by norm_num)]
    exact congrArg _ (Weight.diag μ z i)
  · intro j _ ne
    unfold e
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (h.cross mp i j (Ne.symm ne))
  · simp

def dir (v w : First.V) (t : ℝ) (x : X) :=
  Deformation.combine v w (fun i => r i x) / (t:ℂ)

theorem dirInt (v w : First.V) (t : ℝ) : MemLp (dir r v w t) ⊤ μ := by
  unfold dir Deformation.combine
  simp only [Fin.sum_univ_three,div_eq_mul_inv]
  have m (i : Fin 3) := (Lp.memLp (r i)).const_mul ((w i:ℂ) - (v i:ℂ)*Complex.I)
  simp_rw [mul_comm _ (t:ℂ)⁻¹]
  exact (((m 0).add (m 1)).add (m 2)).const_mul _

theorem directional {f : Fin 3 → X ≃ᵐ X}
    (mp : ∀ i, MeasurePreserving (f i) μ μ) (h : Weight.Law μ f (boost g r))
    (v w : First.V) {t : ℝ} (ht : 0 < t) (size : t^2 = First.sq v + First.sq w) :
    (∫ x, ‖dir r v w t x‖^2 * mag g x ∂μ) =
      ∫ x, rms (fun i => r i x) * mag g x ∂μ := by
  let d (i : Fin 3) := ((w i:ℂ) - (v i:ℂ)*Complex.I)/(t:ℂ)
  have d2 (i : Fin 3) : ‖d i‖^2 = (w i^2+v i^2)/t^2 := by
    unfold d
    rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp [Complex.sq_norm,Complex.normSq_apply]
    ring
  have unit : (∑ i, ‖d i‖^2) = 1 := by
    simp only [Fin.sum_univ_three,d2,← add_div]
    rw [div_eq_iff (by positivity : t^2 ≠ 0),size,First.sq,First.sq]
    ring
  have eq (x : X) : ‖dir r v w t x‖^2 * mag g x = ‖∑ i, d i * boost g r i x‖^2 := by
    have e : (∑ i, d i * boost g r i x) = (Real.sqrt (mag g x) : ℂ) * dir r v w t x := by
      simp only [dir,Deformation.combine,d,boost,Finset.sum_div,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (nonneg g x),mul_comm]
  simp_rw [eq]
  rw [power mp _ h (boostInt g r),unit,one_mul,
    ← integral_finset_sum _ (fun i _ => (boostInt g r i).norm.integrable_sq),← integral_div]
  simp only [boosted,← Finset.sum_mul,rms,div_mul_eq_mul_div]

theorem trace_dir {f : Fin 3 → X ≃ᵐ X}
    (mp : ∀ i, MeasurePreserving (f i) μ μ) (h : Weight.Law μ f (boost g r))
    (v w : First.V) {t : ℝ} (ht : 0 < t) (size : t^2 = First.sq v + First.sq w)
    (d : Lp ℂ ⊤ μ) (hd : ∀ᵐ x ∂μ, d x = (rms (fun i => r i x) : ℂ)) :
    2 * avg (fun i => ∫ x, Correct.weight (dir r v w t x) (dir r v (-w) t x)
      (g i x) ∂μ) = 2 * avg (fun i => (wPair μ).apply d (g i) (g i)) := by
  have collapse (u : First.V) (e : t^2 = First.sq v + First.sq u) :
      (∑ i, ∫ x, ‖dir r v u t x‖^2 * ‖g i x‖^2 ∂μ) =
        ∑ i, (wPair μ).apply d (g i) (g i) := by
    rw [← integral_finset_sum _ fun i _ => magInt g i _ (dirInt r v u t)]
    simp only [← Finset.mul_sum]
    change (∫ x, ‖dir r v u t x‖^2 * mag g x ∂μ) = _
    rw [directional g r mp h v u ht e]
    simp_rw [wPair_apply]
    rw [← integral_finset_sum _ fun i _ => wInt μ d (g i) (g i)]
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    have diag (w : ℂ) : (w * star w).re = ‖w‖^2 := by
      rw [← real_inner_self_eq_norm_sq,Complex.inner]
      rfl
    simp only [hx,Complex.ofReal_re,diag,← Finset.mul_sum,mag]
  have neg : t^2 = First.sq v + First.sq (-w) := by simpa [First.sq] using size
  have e (i : Fin 3) : (∫ x, Correct.weight (dir r v w t x) (dir r v (-w) t x)
      (g i x) ∂μ) = ((∫ x, ‖dir r v w t x‖^2 * ‖g i x‖^2 ∂μ) +
      ∫ x, ‖dir r v (-w) t x‖^2 * ‖g i x‖^2 ∂μ)/2 := by
    simp only [Correct.weight,div_mul_eq_mul_div,add_mul,integral_div]
    rw [integral_add (magInt g i _ (dirInt r v w t)) (magInt g i _ (dirInt r v (-w) t))]
  have a := collapse w size
  have b := collapse (-w) neg
  simp only [avg,Fin.sum_univ_three,e] at a b ⊢
  linarith only [a,b]
end Energy
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
namespace Quadratics
open Deformation.Expansion
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam)

theorem weighted (v w : First.V) {t0 : ℝ} (ht : 0 < t0)
    (size : t0^2 = First.sq v + First.sq w) :
    2*avg (fun i => ∫ x, Correct.weight (Deformation.combine v w (m.row t x)/(t0:ℂ))
      (Deformation.combine v (-w) (m.row t x)/(t0:ℂ))
      (grad p (q.firstRep c b.iso i) x) ∂area ν) ≤ ((m.samples c h s l).coeff hl).T := by
  have gr : ∀ i, ∀ᵐ x ∂area ν, Energy.mag (h.firstT c b.iso) (q.orbit.mirrors.g i x) =
      Energy.mag (h.firstT c b.iso) x := by
    intro i
    filter_upwards [q.projected_law c b.iso b l.laws.t (h.first_meas c b.iso) i] with x e
    simp only [Energy.mag,Patches.firstT,e,norm_mul,b.unit,one_mul]
    fin_cases i <;> simp [State.vect,Fin.sum_univ_three] <;> ring
  have wr := Energy.law _ _ gr (weight_law q b m.corrected (m.corrected_law c h))
  let a := h.raw m.raw
  let u := h.corrected c b m.corrected
  have bounds := h.bounds b s m.raw m.base m.law
  have close := h.near c b (m.weights c h)
  let z := a.seed u bounds close Cub.actual.norms.2.2.1
  have law : z.Law q.orbit.mirrors :=
    a.laws u bounds close Cub.actual.norms.2.2.1 (h.raw_covariance b m.raw m.law)
      (h.true_covariance b c l.laws m.corrected (m.corrected_law c h))
  have sz : z.Size := Moment.control (triangleAtlas ν q.res q.lengths q.orbit charts) z
    q.reaches law (q.sector (h.reference s m.raw m.base)) Cub.actual.beltrami
    (allowance.bounds Cub.actual.norms.2.2.1).2.2.1
  let d := (average z.q sz).val true
  have hd : ∀ᵐ x ∂area ν, d x = (rms (fun i => m.corrected i x) : ℂ) := average_ae z.q sz true
  have result := Energy.trace_dir _ _ q.orbit.mirrors.mp wr v w ht size d hd
  refine le_of_eq (Eq.trans ?_ (Eq.trans result ?_))
  · apply congrArg (fun f => 2 * avg f)
    funext i
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (m.point_rep t),h.firstT_ae c b.iso i] with x z k
    rw [show m.row t x = fun i => m.corrected i x from funext z]
    simp only [Energy.dir,Correct.weight,k,norm_star]
  · rw [avg,← mul_div_assoc]
    rfl

#print axioms weighted
end Quadratics
end
end Bolza.Quasi.Surface
