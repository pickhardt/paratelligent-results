import QRTaylor
import QCenter
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Local lifting of a projective arc into an immersed curve chart. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset Symmetry.Canonical Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000

namespace ArcLift

theorem solve {g u : ℂ → ℂ} (hg : Jets.Hol g) (hu : Jets.Hol u)
    (e : u 0 = g 0) (d : _root_.deriv g 0 ≠ 0) :
    ∃ z : ℂ → ℂ, Jets.Hol z ∧ z 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), g (z t) = u t := by
  have hd : HasStrictDerivAt g (_root_.deriv g 0) 0 :=
    hg.hasStrictFDerivAt.hasStrictDerivAt
  have hf := hd.hasStrictFDerivAt_equiv d
  let w := hf.toPartialHomeomorph g
  have src : (0 : ℂ) ∈ w.source := hf.mem_toPartialHomeomorph_source
  have ha : AnalyticAt ℂ w.symm (u 0) := by
    rw [e]
    exact w.analyticAt_symm' src hg hf.hasFDerivAt.fderiv
  refine ⟨w.symm ∘ u,ha.comp hu,?_,?_⟩
  · rw [Function.comp_apply,e]
    exact w.left_inv src
  · have t : u 0 ∈ w.target := by rw [e]; exact w.map_source src
    filter_upwards [hu.continuousAt.preimage_mem_nhds (w.open_target.mem_nhds t)] with x hx
    exact w.right_inv hx

/-- A polynomial divided difference that specializes to the gradient
along the diagonal. -/
def polar (p q : Triple) : Triple :=
  ![(p 0^2 + p 0*q 0 + q 0^2)*p 1 + q 2^3,
    (p 1^2 + p 1*q 1 + q 1^2)*p 2 + q 0^3,
    (p 2^2 + p 2*q 2 + q 2^2)*p 0 + q 1^3]

theorem diagonal (p : Triple) (k : Fin 3) : polar p p k = kleinGrad p k := by
  fin_cases k <;> simp [polar,kleinGrad] <;> ring_nf <;> simp

theorem difference (p q : Triple) :
    ∑ i, polar p q i * (p i - q i) = klein p - klein q := by
  simp [Fin.sum_univ_three,polar,klein]
  ring

theorem complete {f g : ℂ → Triple} (hf : ∀ i, ContinuousAt (fun t => f t i) 0)
    (hg : ∀ i, ContinuousAt (fun t => g t i) 0) (base : f 0 = g 0) (k : Fin 3)
    (n : kleinGrad (f 0) k ≠ 0) (a : ∀ᶠ t in 𝓝 (0:ℂ), klein (f t) = klein (g t))
    (b : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, i ≠ k → f t i = g t i) :
    ∀ᶠ t in 𝓝 (0:ℂ), f t = g t := by
  have c : ContinuousAt (fun t => polar (f t) (g t) k) 0 := by
    fin_cases k <;> simp [polar] <;> fun_prop
  have d : polar (f 0) (g 0) k ≠ 0 := by rw [← base,diagonal]; exact n
  filter_upwards [a,b,c.eventually_ne d] with t ht he hn
  funext i
  by_cases e : i = k
  · subst i
    have h := difference (f t) (g t)
    rw [ht,sub_self,sum_eq_single k] at h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
    · intro j _ hj
      rw [he j hj,sub_self,mul_zero]
    · simp
  · exact he i e

theorem tangent (h : ℂ → Triple) (hh : ∀ i, Jets.Hol (fun t => h t i))
    (ch : ∀ᶠ t in 𝓝 (0:ℂ), klein (h t)=0) (n : h 0 ≠ 0)
    (reg : regular (h 0) (velocity h 0)) : Tangent (h 0) (velocity h 0) := by
  have q (i : Fin 3) : HasDerivAt (fun z => h z i) (velocity h 0 i) 0 :=
    (hh i).differentiableAt.hasDerivAt
  have d : HasDerivAt (fun z => klein (h z)) (dK (h 0) (velocity h 0)) 0 := by
    convert ((((q 0).pow 3).mul (q 1)).add (((q 1).pow 3).mul (q 2))).add
      (((q 2).pow 3).mul (q 0)) using 1
    simp [dK,kleinGrad,Fin.sum_univ_three]
    ring
  exact ⟨n,ch.self_of_nhds,d.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq ch),reg⟩

theorem coordinates {p v : Triple} (hp : Tangent p v) :
    ∃ i j k : Fin 3, p i ≠ 0 ∧ v j * p i - p j * v i ≠ 0 ∧
      kleinGrad p k ≠ 0 ∧ ∀ l, l ≠ k → l = i ∨ l = j := by
  obtain ⟨k,hk⟩ : ∃ k, kleinGrad p k ≠ 0 := by
    by_contra! e
    exact klein_smooth hp.ne (funext e)
  suffices ∃ i j : Fin 3, v j * p i - p j * v i ≠ 0 ∧ ∀ l, l ≠ k → l = i ∨ l = j by
    obtain ⟨i,j,d,u⟩ := this
    by_cases hi : p i = 0
    · have hj : p j ≠ 0 := fun e => d (by simp [hi,e])
      exact ⟨j,i,k,hj,fun e => d (by linear_combination -e),hk,fun l h => (u l h).symm⟩
    · exact ⟨i,j,k,hi,d,hk,u⟩
  have hw : wedge p v (fun l => if k=l then 1 else 0) ≠ 0 := by
    rw [hp.adjunction]
    exact mul_ne_zero hp.nonzero (by simpa [dK,mul_ite] using hk)
  fin_cases k
  · refine ⟨1,2,?_,by decide⟩
    simp +decide [wedge,det] at hw
    intro e
    apply hw
    linear_combination e
  · refine ⟨2,0,?_,by decide⟩
    simp +decide [wedge,det] at hw
    intro e
    apply hw
    linear_combination e
  · refine ⟨0,1,?_,by decide⟩
    simp +decide [wedge,det] at hw
    intro e
    apply hw
    linear_combination e
end ArcLift

/-- Match projective coordinates by the one-variable analytic inverse
function theorem. The third coordinate is then forced by the quartic. -/
theorem lift_germ (f h : ℂ → Triple) (hf : ∀ i, Jets.Hol (fun t => f t i))
    (hh : ∀ i, Jets.Hol (fun t => h t i))
    (cf : ∀ᶠ t in 𝓝 (0:ℂ), klein (f t)=0)
    (ch : ∀ᶠ t in 𝓝 (0:ℂ), klein (h t)=0)
    (ne : f 0 ≠ 0) (reg : regular (h 0) (velocity h 0))
    (sp : SamePoint (f 0) (h 0)) :
    ∃ z r : ℂ → ℂ, Jets.Hol z ∧ Jets.Hol r ∧ z 0 = 0 ∧ r 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), f t = r t • h (z t) := by
  obtain ⟨a,ha,ea⟩ := sp
  have nh : h 0 ≠ 0 := fun e => ne (by rw [ea,e,smul_zero])
  obtain ⟨i,j,k,hi,d,hk,other⟩ :=
    ArcLift.coordinates (ArcLift.tangent h hh ch nh reg)
  have ni : f 0 i ≠ 0 := by rw [ea,Pi.smul_apply,smul_eq_mul];exact mul_ne_zero ha hi
  let g := fun t => h t j / h t i
  let u := fun t => f t j / f t i
  have base : u 0 = g 0 := by
    simp only [u,g,ea,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha]
  have deriv_ne : _root_.deriv g 0 ≠ 0 := by
    have m := ((hh j).differentiableAt.hasDerivAt.div
      (hh i).differentiableAt.hasDerivAt hi).deriv
    unfold g
    rw [m]
    exact div_ne_zero d (pow_ne_zero _ hi)
  obtain ⟨z,hz,ez,ratio⟩ := ArcLift.solve ((hh j).fun_div (hh i) hi)
    ((hf j).fun_div (hf i) ni) base deriv_ne
  let r := fun t => f t i / h (z t) i
  have nz : h (z 0) i ≠ 0 := by rw [ez];exact hi
  have hr : Jets.Hol r := (hf i).fun_div ((hh i).comp_of_eq hz ez) nz
  have er : r 0 = a := by
    simp only [r,ez,ea,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi]
  refine ⟨z,r,hz,hr,ez,er.symm ▸ ha,?_⟩
  have hn : kleinGrad (f 0) k ≠ 0 := by
    have e : kleinGrad (f 0) k = a^3 * kleinGrad (h 0) k := by
      rw [ea]
      fin_cases k <;> simp [kleinGrad] <;> ring
    exact e.symm ▸ mul_ne_zero (pow_ne_zero _ ha) hk
  have t : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [ez] using hz.continuousAt.tendsto
  apply ArcLift.complete (g:=fun x => r x • h (z x)) (fun l => (hf l).continuousAt)
    (fun l => hr.continuousAt.mul ((hh l).comp_of_eq hz ez).continuousAt)
    (by simp only [ez,er,ea]) k hn
  · filter_upwards [cf,t.eventually ch] with x hx hy
    rw [hx,klein_smul,hy,mul_zero]
  · filter_upwards [ratio,(hf i).continuousAt.eventually_ne ni,
      t.eventually ((hh i).continuousAt.eventually_ne hi)] with x e nx mx
    intro l hl
    rcases other l hl with rfl|rfl
    · exact (div_mul_cancel₀ _ mx).symm
    · have w := (div_eq_div_iff mx nx).mp e
      change f x l = f x i / h (z x) i * h (z x) l
      rw [div_mul_eq_mul_div,eq_div_iff mx]
      linear_combination -w

#print axioms lift_germ
end
end Klein.Stability.Tiles.Triangulation
