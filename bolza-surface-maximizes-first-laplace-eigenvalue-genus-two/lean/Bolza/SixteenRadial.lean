import SixteenWeighted
import SixteenAngular
import SixteenJet
import FifteenRadial

/-! # Radial test functions from a pair of holomorphic functions

The signed disk test extends by zero outside the smaller disk.
Subtracting the nested disk indicators gives the annulus test, with
no separate assumption on its area or its boundary. In both integrals
against U the metric factor of the one-forms cancels the area density.
-/
namespace Bolza.Disk
open Metric MeasureTheory Set Bolza.Crossing Bolza.Crossing.DiskTests
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} {p : ℂ → X} {P : JetPair ν} {x : X} {f g : ℂ → ℂ}

theorem Chart.lifted (h : Chart ν p) {b : ℝ} (hb : 0 ≤ b) (hlt : b < 1)
    (hinj : InjOn p (patch b)) (w : ℝ → ℝ) (hw : Continuous w)
    {U : X → ℝ} {F : ℂ → ℝ} (hF : ContinuousOn F (ball 0 1))
    (hu : ∀ z ∈ ball (0:ℂ) 1, U (p z) = (1-‖z‖^2)^2 * F z) :
    Integrable (fun y => extend p b (fun z => w (‖z‖^2)) y * U y) ν ∧
    (∫ y, extend p b (fun z => w (‖z‖^2)) y * U y ∂ν) =
      ∫ t in (0:ℝ)..b, w t * average F t := by
  rw [h.mul hlt _ hu]
  simp only [← mul_assoc]
  obtain ⟨hi,he⟩ := h.weighted hb hlt hinj (fun t => w t * (1-t)^2)
    (by fun_prop) hF
  refine ⟨hi, he.trans ?_⟩
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hb] at ht
  dsimp only
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_pos.mpr (ht.2.trans_lt hlt)).ne')]

private def signedWeight (t : ℝ) := (1-t)^2 * (1-c*t)
private def cut (p : ℂ → X) (b : ℝ) := extend p b (fun _ => 1)
private def ringCut (p : ℂ → X) := fun y => cut p s y - cut p 0.1 y

omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem ringCut_sq (p : ℂ → X) (y : X) : ringCut p y ^ 2 = ringCut p y := by
  have sub : p '' patch 0.1 ⊆ p '' patch s := image_mono (patch_mono (by norm_num [s]))
  by_cases hi : y ∈ p '' patch 0.1
  · simp [ringCut,cut,extend_one,hi,sub hi]
  · by_cases ho : y ∈ p '' patch s <;> simp [ringCut,cut,extend_one,hi,ho]

private theorem ringCut_area (h : Chart ν p) (hinj : InjOn p (patch s)) :
    Integrable (ringCut p) ν ∧
      (∫ y, ringCut p y ∂ν) = ∫ t in (0.1:ℝ)..s, ((1-t)⁻¹)^2 := by
  have aux (b : ℝ) (hb : 0 ≤ b) (hs : b ≤ s) :
      Integrable (cut p b) ν ∧
      (∫ y, cut p b y ∂ν) = ∫ t in (0:ℝ)..b, ((1-t)⁻¹)^2 := by
    simpa only [cut, one_div, inv_pow] using
      h.radial hb (hs.trans_lt (by norm_num [s])) (hinj.mono (patch_mono hs))
        (fun _ => 1) continuous_const
  obtain ⟨io,ho⟩ := aux s (by norm_num [s]) le_rfl
  obtain ⟨ii,hi⟩ := aux 0.1 (by norm_num) (by norm_num [s])
  have cont : ContinuousOn (fun t => ((1-t)⁻¹)^2) (Icc (0:ℝ) s) :=
    (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t => 1-t) (Icc (0:ℝ) s))
      (fun _ ht => (sub_pos.mpr (ht.2.trans_lt (by norm_num [s]))).ne')).pow 2
  refine ⟨io.sub' ii, ?_⟩
  unfold ringCut
  rw [integral_sub io ii, ho, hi]
  exact intervalIntegral.integral_interval_sub_left
    (cont.intervalIntegrable_of_Icc (by norm_num [s]))
    ((cont.mono (Icc_subset_Icc_right (by norm_num [s] : (0.1:ℝ) ≤ s))).intervalIntegrable_of_Icc
      (by norm_num))

private theorem ringCut_prod (h : Chart ν p) (hinj : InjOn p (patch s))
    {U : X → ℝ} {F : ℂ → ℝ} (hF : ContinuousOn F (ball 0 1))
    (hu : ∀ z ∈ ball (0:ℂ) 1, U (p z) = (1-‖z‖^2)^2 * F z) :
    Integrable (fun y => ringCut p y * U y) ν ∧
      (∫ y, ringCut p y * U y ∂ν) = ∫ t in (0.1:ℝ)..s, average F t := by
  have aux (b : ℝ) (hb : 0 ≤ b) (hs : b ≤ s) :
      Integrable (fun y => cut p b y * U y) ν ∧
      (∫ y, cut p b y * U y ∂ν) = ∫ t in (0:ℝ)..b, average F t := by
    simpa only [cut, one_mul] using
      h.lifted hb (hs.trans_lt (by norm_num [s])) (hinj.mono (patch_mono hs))
        (fun _ => 1) continuous_const hF hu
  obtain ⟨io,ho⟩ := aux s (by norm_num [s]) le_rfl
  obtain ⟨ii,hi⟩ := aux 0.1 (by norm_num) (by norm_num [s])
  simp only [ringCut, sub_mul]
  refine ⟨io.sub' ii, ?_⟩
  rw [integral_sub io ii, ho, hi]
  exact intervalIntegral.integral_interval_sub_left
    ((average_cont hF (by norm_num [s]) (by norm_num [s])).intervalIntegrable_of_Icc
      (by norm_num [s]))
    ((average_cont hF (by norm_num) (by norm_num)).intervalIntegrable_of_Icc (by norm_num))

private theorem signed_area (h : Chart ν p) (hinj : InjOn p (patch s)) :
    let W := extend p r (fun z => signedWeight (‖z‖^2))
    Integrable W ν ∧ Integrable (fun y => W y ^ 2) ν ∧
    (∫ y, W y ∂ν) = (∫ t in (0:ℝ)..r, 1-c*t) ∧
    (∫ y, W y ^ 2 ∂ν) = ∫ t in (0:ℝ)..r, (1-t)^2*(1-c*t)^2 := by
  have hi := hinj.mono (patch_mono (by norm_num [r,s] : r ≤ s))
  have h₀ : 0 ≤ r := by norm_num [r]
  have h₁ : r < 1 := by norm_num [r]
  have hc : Continuous signedWeight := by unfold signedWeight; fun_prop
  obtain ⟨iw,hw⟩ := h.radial h₀ h₁ hi signedWeight hc
  obtain ⟨iq,hq⟩ := h.radial h₀ h₁ hi (fun t => signedWeight t ^ 2) (hc.pow 2)
  dsimp only
  rw [extend_sq]
  refine ⟨iw,iq,hw.trans ?_,hq.trans ?_⟩
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₀] at ht
    dsimp only
    rw [signedWeight, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_pos.mpr (ht.2.trans_lt h₁)).ne')]
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₀] at ht
    dsimp only
    rw [div_eq_iff (pow_ne_zero _ (sub_pos.mpr (ht.2.trans_lt h₁)).ne'), signedWeight]
    ring

theorem radial_exists (h : Chart ν p) (hinj : InjOn p (patch 0.3547))
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hu : ∀ z ∈ Metric.ball (0:ℂ) 1, P.U (p z) = (1-‖z‖^2)^2 * energy f g z)
    (hc : AtCenter P x f g) : Nonempty (RadialData P x) := by
  have e : ContinuousOn (energy f g) (Metric.ball 0 1) :=
    (hf.continuousOn.norm.pow 2).add (hg.continuousOn.norm.pow 2)
  obtain ⟨u, hu₀, hu₁, fu⟩ := angular hf
  obtain ⟨v, hv₀, hv₁, gv⟩ := angular hg
  obtain ⟨iw,iw₂,mw,sw⟩ := signed_area h hinj
  obtain ⟨ia,ma⟩ := ringCut_area h hinj
  obtain ⟨iau,eau⟩ := ringCut_prod h hinj e hu
  obtain ⟨iwu,ewu⟩ := h.lifted (b := r) (by norm_num [r]) (by norm_num [r])
    (hinj.mono (patch_mono (by norm_num [r]))) signedWeight
    (by unfold signedWeight; fun_prop) e hu
  refine ⟨{
    w := extend p r (fun z => signedWeight (‖z‖^2))
    ann := ringCut p
    b := first f g
    wronskian := hc.jet.2.1
    intW := iw
    intW2 := iw₂
    intWU := iwu
    intA := ia
    intA2 := ia.congr (Filter.Eventually.of_forall fun y => (ringCut_sq p y).symm)
    intAU := iau
    massW := mw
    sqW := sw
    massA := ma
    indicator := Filter.Eventually.of_forall (ringCut_sq p)
    A := average (energy f g)
    coeff := fun i => ‖u i‖^2 + ‖v i‖^2
    cont := average_cont e (by norm_num [s]) (by norm_num [s])
    series := ?_
    nonneg := fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)
    at_zero := by rw [hu₀,hv₀]; exact hc.jet.1
    at_one := by rw [hu₁,hv₁]; exact hc.jet.2.2
    disk := ewu
    annulus := eau
  }⟩
  intro t ht
  have hlt := ht.2.trans_lt (by norm_num [s] : s < 1)
  rw [average_energy hf hg ht.1 hlt]
  simpa only [add_mul] using (fu t ht.1 hlt).add (gv t ht.1 hlt)

def radialData (h : Chart ν p) (hinj : InjOn p (patch 0.3547))
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hu : ∀ z ∈ Metric.ball (0:ℂ) 1, P.U (p z) = (1-‖z‖^2)^2 * energy f g z)
    (hc : AtCenter P x f g) : RadialData P x :=
  Classical.choice (radial_exists h hinj hf hg hu hc)

#print axioms radial_exists
#print axioms radialData
end
end Bolza.Disk
