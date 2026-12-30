import QCenter
import QRTaylor

/-! The oriented germ of the canonical differential. A homogeneous evaluation
representing a harmonic field is analytic in the same local parameter. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Filter Topology
open Symmetry.Canonical _root_.Metric
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 27000

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : Trivialization μ}

namespace Disks
variable (b : Disks d)

def germ (x : S) (w : ℂ) :=
  orientTriple (d.orientation x) (canonical (b.P x (direct (d.orientation x) w))
    (velocity (b.P x) (direct (d.orientation x) w)))

private theorem reverse_deriv {f : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt f a (conj z)) :
    HasDerivAt (fun w => conj (f (conj w))) (conj a) z := by
  have c : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_conj.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using hw
  have l := (Complex.continuous_conj.continuousAt (x := a)).tendsto.comp
    (h.tendsto_slope_zero.comp c)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa [Function.comp_def,smul_eq_mul] using l

private theorem orient_holo (e : Bool) {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (ball 0 1)) :
    Jets.Hol (fun w => direct e (f (direct e w))) := by
  have hx := isOpen_ball.mem_nhds origin
  cases e
  · have d' : DifferentiableOn ℂ (fun w => conj (f (conj w))) (ball 0 1) := by
      intro w hw
      have hk : conj w ∈ ball (0:ℂ) 1 := by simpa [mem_ball] using hw
      exact (reverse_deriv (h.differentiableAt (isOpen_ball.mem_nhds hk)).hasDerivAt
        (z:=w)).differentiableAt.differentiableWithinAt
    exact d'.analyticAt hx
  · exact h.analyticAt hx

theorem germ_holo (x : S) (i : Fin 3) : Jets.Hol (fun w => b.germ x w i) :=
  orient_holo (d.orientation x) (b.forms.holo x i)

theorem germ_zero (x : S) : b.germ x 0 = b.forms.v x := by
  simp only [germ,map_zero]
  simpa only [forms,formsAt,p,v,facePath,Complex.ofReal_zero] using
    (turned_value (b.jet x origin) (d.orientation x)).symm

private theorem scale_ne (x : S) (z : ℂ) (hz : ‖z‖ < 1) :
    b.forms.scale x z ≠ 0 := by
  have h : 0 < 1 - ‖z‖ ^ 2 := by nlinarith only [hz,norm_nonneg z]
  have n : d.phase x z ≠ 0 := norm_ne_zero_iff.mp (by rw [d.unit x z hz];norm_num)
  have ne : d.factor x z ≠ 0 := mul_ne_zero n (Complex.ofReal_ne_zero.mpr
    (pow_ne_zero _ h.ne'))
  rw [← b.forms.square x z hz] at ne
  exact fun e => ne (by simp [e])

private theorem germ_scale (x : S) (w : ℂ) (hw : ‖w‖ < 1) :
    let e := d.orientation x
    let z := direct e w
    b.germ x w = direct e (b.forms.scale x z)⁻¹ • b.forms.v (d.pt x z) := by
  intro e z
  have hz : ‖z‖ < 1 := by cases h : d.orientation x <;> simp [z,e,h,direct_value,hw]
  have ne := b.scale_ne x z hz
  funext i
  change direct e (b.forms.localForm x i z) = direct e (b.forms.scale x z)⁻¹ *
    b.forms.v (d.pt x z) i
  have u : direct e (direct e (b.forms.v (d.pt x z) i)) = b.forms.v (d.pt x z) i := by
    cases e <;> simp [direct_value]
  rw [← u,←direct_mul,show direct e (b.forms.v (d.pt x z) i) = _ from
    b.forms.change x z hz i, inv_mul_cancel_left₀ ne]

theorem read_holo (q : harmonicSpace d) (F : Triple → ℂ)
    (law : ∀ x : S, ∀ c : ℂ, c ≠ 0 → F (c • b.forms.v x) = c^2 * bel (d.orientation x) (q.val x))
    (x : S) : Jets.Hol (fun w => F (b.germ x w)) := by
  obtain ⟨f,hf,he⟩ := q.property.2 x
  refine (orient_holo (d.orientation x) hf).congr ?_
  filter_upwards [isOpen_ball.mem_nhds origin] with w hw
  let e := d.orientation x
  let z := direct e w
  have hw' : ‖w‖ < 1 := by simpa [mem_ball] using hw
  have hz : ‖z‖ < 1 := by cases h : d.orientation x <;> simp [z,e,h,direct_value,hw']
  have ne := b.scale_ne x z hz
  have n : direct e (b.forms.scale x z)⁻¹ ≠ 0 := (map_ne_zero_iff
    (direct e) (direct e).injective).mpr (inv_ne_zero ne)
  have r : bel (d.orientation (d.pt x z)) (q.val (d.pt x z)) =
      direct e (d.read x z (q.val (d.pt x z))) := by
    unfold e Trivialization.read
    cases d.orientation x <;> cases d.orientation (d.pt x z) <;> simp [bel,direct_value]
  have t : direct e (b.forms.scale x z)⁻¹ ^ 2 = direct e ((b.forms.scale x z)⁻¹ ^ 2) := by
    rw [sq,sq,direct_mul]
  change direct e (f z) = F (b.germ x w)
  rw [b.germ_scale x w hw', law _ _ n, r,t,← direct_mul, he z hz,← b.forms.square x z hz,
    inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 ne)]

private theorem germ_expression (x : S) {w : ℂ} (h : w ∈ ball (0:ℂ) 1) :
    let e := d.orientation x
    let z := direct e w
    b.germ x w = canonical (orientTriple e (b.P x z)) (orientTriple e (velocity (b.P x) z)) ∧
      Tangent (orientTriple e (b.P x z)) (orientTriple e (velocity (b.P x) z)) := by
  intro e z
  have m : z ∈ ball (0:ℂ) 1 := by
    cases k : d.orientation x <;> simpa [z,e,k,direct_value,mem_ball] using h
  exact ⟨(turned_value (b.jet x m) e).symm, turned (b.jet x m) e⟩

theorem germ_curve (x : S) : ∀ᶠ t in 𝓝 (0:ℂ), klein (b.germ x t) = 0 := by
  filter_upwards [isOpen_ball.mem_nhds origin] with t ht
  obtain ⟨ha,hb⟩ := b.germ_expression x ht
  rw [ha]
  exact hb.canonical_curve

theorem germ_reg (x : S) : regular (b.germ x 0) (velocity (b.germ x) 0) := by
  have path := along_curve (p := b.germ x) (z := 0)
    (fun i => (b.germ_holo x i).differentiableAt) (by simp) complex_path
  rw [one_smul] at path
  have rel : ∀ᶠ t in 𝓝 (0:ℝ), SamePoint (b.germ x (t : ℝ)) (facePath d b.P x t) := by
    have lim := complex_path.continuousAt.tendsto
    rw [Complex.ofReal_zero] at lim
    filter_upwards [lim (isOpen_ball.mem_nhds origin)] with t ht
    obtain ⟨ha,hb⟩ := b.germ_expression x (w:=(t:ℂ)) ht
    have e : direct (d.orientation x) (t:ℂ) = t := by cases d.orientation x <;> simp [direct_value]
    rw [e] at ha hb
    exact ⟨_, hb.nonzero, ha⟩
  obtain ⟨r,c,hr,hp,hv⟩ := path.related (b.direction x) (b.frame x).ne rel
  rw [Complex.ofReal_zero] at hp
  obtain ⟨w,hw⟩ := (b.frame x).immersion
  refine ⟨w,?_⟩
  change b.germ x 0 = r • b.p x at hp
  change velocity (b.germ x) 0 = r • b.v x + c • b.p x at hv
  rw [hp,hv,show wedge (r • b.p x) (r • b.v x + c • b.p x) w = r^2 * wedge (b.p x) (b.v x) w
    by simp [wedge,det];ring]
  exact mul_ne_zero (pow_ne_zero 2 hr) hw

#print axioms germ_curve
#print axioms germ_reg
#print axioms germ_holo
#print axioms germ_zero
#print axioms read_holo
end Disks
end
end Klein.Stability.Tiles.Triangulation
