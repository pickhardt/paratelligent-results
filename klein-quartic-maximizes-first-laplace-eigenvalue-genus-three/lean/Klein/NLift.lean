import NArea
import NHolonomy

/-! # The covering along a shortest geodesic of the quartic
An element of the deck group of minimal trace is conjugate to a dilation. The
covering in the coordinate of its axis satisfies all hypotheses of a lift. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open scoped UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

theorem half_exp {x c : ℝ} (hx : 1 < x) (hc : 0 < c) (h : x+x⁻¹ = 2*cosh c) : x = exp c := by
  have p : 0 < x := by linarith
  have e := exp_pos c
  rw [cosh_eq,exp_neg] at h
  have f : (x-exp c)*(x*exp c-1) = 0 := by
    have a : x*x⁻¹ = 1 := mul_inv_cancel₀ p.ne'
    have b : exp c*(exp c)⁻¹ = 1 := mul_inv_cancel₀ e.ne'
    linear_combination x*exp c*h-exp c*a+x*b
  have g : 1 < exp c := one_lt_exp_iff.mpr hc
  rcases mul_eq_zero.mp f with k|k
  · linarith
  · nlinarith

/-- A matrix with the trace of a dilation is conjugate to it, up to sign. -/
theorem conjugate {g : SL(2,ℝ)} {L : ℝ} (hL : 0 < L) (tr : |g 0 0+g 1 1| = 2*cosh (L/2)) :
    ∃ B : SL(2,ℝ), B*vertical L*B⁻¹ = g ∨ B*vertical L*B⁻¹ = -g := by
  have det : g.val 0 0*g.val 1 1-g.val 0 1*g.val 1 0 = 1 := by
    have h := g.property; rwa [Matrix.det_fin_two] at h
  have big : 2 < |g.val 0 0+g.val 1 1| := by
    change _ = _ at tr
    have : 1 < cosh (L/2) := one_lt_cosh.mpr (by positivity)
    change |g.val 0 0+g.val 1 1| = _ at tr
    rw [tr]; linarith
  obtain ⟨p,q,r,s,l,pos,hl,t,up,down⟩ := Classical.choice (Klein.Holonomy.axis det big)
  have hw := Real.sqrt_pos.mpr pos
  have sq := Real.mul_self_sqrt pos.le
  set w := √(p*s-q*r)
  let P : SL(2,ℝ) := ⟨!![p/w,q/w;r/w,s/w],by
    rw [Matrix.det_fin_two_of]; field_simp; linarith⟩
  have el : |l| = exp (L/2) := by
    refine half_exp hl (by positivity) ?_
    rw [←tr]
    rw [t,←abs_inv]
    rcases le_or_gt 0 l with k|k
    · rw [abs_of_nonneg k,abs_of_nonneg (inv_nonneg.mpr k),abs_of_nonneg (add_nonneg k (inv_nonneg.mpr k))]
    · rw [abs_of_neg k,abs_of_neg (inv_lt_zero.mpr k),abs_of_neg (add_neg k (inv_lt_zero.mpr k))]; ring
  have ei : |l⁻¹| = exp (-L/2) := by rw [abs_inv,el,←exp_neg]; congr 1; ring
  refine ⟨P⁻¹,?_⟩
  have key (ε : ℝ) (h1 : exp (L/2) = ε*l) (h2 : exp (-L/2) = ε*l⁻¹) :
      (vertical L).val*P.val = ε • (P.val*g.val) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vertical,P,Matrix.mul_apply,Fin.sum_univ_two,h1,h2,
      Matrix.vecMul,dotProduct]
    · linear_combination -(ε/w)*up.1
    · linear_combination -(ε/w)*up.2
    · linear_combination -(ε/w)*down.1
    · linear_combination -(ε/w)*down.2
  rcases le_or_gt 0 l with k|k
  · left
    have h := key 1 (by rw [←el,abs_of_nonneg k,one_mul]) (by rw [←ei,abs_of_nonneg (inv_nonneg.mpr k),one_mul])
    rw [one_smul] at h
    have h' : vertical L*P = P*g := Subtype.ext h
    rw [inv_inv,mul_assoc,h',inv_mul_cancel_left]
  · right
    have h := key (-1) (by rw [←el,abs_of_neg k]; ring) (by rw [←ei,abs_of_neg (inv_lt_zero.mpr k)]; ring)
    have h' : vertical L*P = P*(-g) := by
      apply Subtype.ext
      refine h.trans ?_
      change (-1:ℝ) • (P.val*g.val) = P.val*(-g.val)
      rw [Matrix.mul_neg,neg_smul,one_smul]
    rw [inv_inv,mul_assoc,h',inv_mul_cancel_left]

theorem signed_neg {g : SL(2,ℝ)} (h : g ∈ signed) : -g ∈ signed := by
  rcases h with h|h
  · right; rwa [neg_neg]
  · exact Or.inl h

/-- The covering in the coordinate of an axis. -/
def axisLift (u : UpperUniformization) {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) (B : SL(2,ℝ))
    (h : vertical L ∈ deck B) : Lift L u.area where
  Γ := deck B
  proj := cover u B
  base := h
  sys := deck_systolic ref B
  fiber := cover_fiber u B
  area := cover_area u B

/-- The length of the shortest geodesics, in terms of the cubic unit. -/
theorem short_length {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) :
    2*cosh (L/2) = 2+3*Hurwitz.eta+Hurwitz.eta^2 := by
  have c : 2*cosh (L/8) = 1+Hurwitz.eta := by rw [ref.polygon,Standard.eta_cos]; ring
  have r := Hurwitz.eta_spec.1
  unfold cubic at r
  have e : cosh (L/2) = 2*(2*cosh (L/8)^2-1)^2-1 := by
    rw [show L/2 = 2*(2*(L/8)) by ring,cosh_two_mul,sinh_sq,cosh_two_mul,sinh_sq]; ring
  have k : cosh (L/8) = (1+Hurwitz.eta)/2 := by linarith
  rw [e,k]
  linear_combination (Hurwitz.eta+3)*r

/-- There is a closed geodesic of the minimal length. -/
theorem short_axis {L : ℝ} {o : Box.Point} (ref : Box.Reference L o) : ∃ B : SL(2,ℝ), vertical L ∈ deck B := by
  obtain ⟨n,t⟩ := Hurwitz.shortElement_spec _ Hurwitz.eta_spec.1
  let g : SL(2,ℝ) := ⟨realMatrix Hurwitz.shortElement.principal,(realMatrix_det _).trans n⟩
  have m : g ∈ signed := Or.inl (KSV.mem _ n)
  have pos : 0 < L := by have := ref.bounds.1; linarith
  have tr : |g 0 0+g 1 1| = 2*cosh (L/2) := by
    change |(realMatrix _) 0 0+(realMatrix _) 1 1| = _
    rw [matrix_trace,t,abs_neg,short_length ref,abs_of_pos]
    have := Hurwitz.eta_spec.2
    positivity
  obtain ⟨B,h|h⟩ := conjugate pos tr
  · exact ⟨B,by rw [deck_mem,h]; exact m⟩
  · exact ⟨B,by rw [deck_mem,h]; exact signed_neg m⟩

#print axioms short_axis
#print axioms axisLift
end
end Klein.Core.Cylinder
