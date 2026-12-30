import RPvData

/-! # Local coefficients at finite points

At a simple branch point a local inverse to the polynomial recovers
x from y². At ordinary points a local inverse to squaring recovers the
chosen sheet from x.
-/
namespace Bolza.Geo.Natural.PrimitiveChart
open Filter Topology
open private Bolza.Geo.Natural.inverse from RPrChart
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000

variable {q : Quintic} {f : ℂ → ℂ}

def yCoord : q.Curve → ℂ
  | none => 0
  | some r => r.val.2

private theorem finite {γ : ℂ → q.Curve} {t : ℂ} (h : Param γ t)
    (r : FinitePoint q) (e : γ t = some r) :
    ContDiffAt ℝ ∞ (q.xCoord ∘ γ) t ∧ ContDiffAt ℝ ∞ (yCoord ∘ γ) t ∧
      ∀ᶠ s in 𝓝 t, ∃ z : FinitePoint q, γ s = some z := by
  obtain ⟨b,u,v,hu,hv,k⟩ := h
  cases b with
  | false =>
    change ∀ᶠ s in 𝓝 t, v s ^ 2 = q.f (u s) ∧ γ s = q.aff (u s,v s) at k
    refine ⟨hu.congr_of_eventuallyEq ?_,hv.congr_of_eventuallyEq ?_,?_⟩
    all_goals
      filter_upwards [k] with s hs
      have eq : γ s = some ⟨(u s,v s),hs.1⟩ := hs.2.trans (q.aff_eq _ hs.1)
      first | exact ⟨_,eq⟩ | rw [Function.comp_apply,eq]; rfl
  | true =>
    change ∀ᶠ s in 𝓝 t, v s ^ 2 = q.rev (u s) ∧ γ s = q.inf (u s,v s) at k
    have n : u t ≠ 0 := by
      intro h
      exact Option.noConfusion (show some r = none by
        rw [← e,k.self_of_nhds.2];simp [Quintic.inf,h])
    have sm : ContDiffAt ℝ ∞ (fun s => v s / u s ^ 3) t := by
      simp only [div_eq_mul_inv]
      exact hv.mul ((hu.pow 3).inv (pow_ne_zero 3 n))
    refine ⟨(hu.inv n).congr_of_eventuallyEq ?_,sm.congr_of_eventuallyEq ?_,?_⟩
    all_goals
      filter_upwards [k,hu.continuousAt.eventually_ne n] with s hs nz
      have a : (v s / u s ^ 3) ^ 2 = q.f (u s)⁻¹ := by
        rw [div_pow,hs.1,Quintic.rev,← pow_mul]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ nz)
      have eq : γ s = some ⟨((u s)⁻¹,v s / u s ^ 3),a⟩ := by
        rw [hs.2,Quintic.inf,if_neg nz,q.aff_eq _ a]
      first | exact ⟨_,eq⟩ | rw [Function.comp_apply,eq]; rfl

private theorem ordinary (hf : q.FirstKind f) (r : FinitePoint q)
    (n : r.val.2 ≠ 0) : Nonempty (Chart q f (some r)) := by
  let sq := fun z : ℂ => z ^ 2
  have hw : AnalyticAt ℂ sq r.val.2 := analyticAt_id.pow 2
  have d : deriv sq r.val.2 ≠ 0 := by
    rw [show deriv sq r.val.2 = _ from (hasDerivAt_pow 2 r.val.2).deriv]
    simpa using mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) n
  obtain ⟨g,hg,l,b⟩ := Bolza.Geo.Natural.inverse hw d
  have w : sq r.val.2 = q.f r.val.1 := r.property
  rw [w] at hg b
  let Y := g ∘ q.f
  have hy : AnalyticAt ℂ Y r.val.1 := hg.comp (q.analytic_f _)
  have ey : ∀ᶠ z in 𝓝 r.val.1, Y z ^ 2 = q.f z := (q.analytic_f _).continuousAt.eventually b
  have ye : Y r.val.1 = r.val.2 := by
    rw [show Y r.val.1 = g (q.f r.val.1) from rfl,← w]
    exact l.self_of_nhds
  obtain ⟨a,ha,ea⟩ := hf.affine id Y _ analyticAt_id hy ey
  refine ⟨⟨q.xCoord,a,id,ha,?_,?_⟩⟩
  · intro z e _
    cases Option.some.inj e
    have k := ea.self_of_nhds (ye ▸ n)
    exact ⟨rfl,by simpa [Quintic.xCoord,ye] using k⟩
  intro γ t h e
  obtain ⟨sm,hv,k⟩ := finite h r e
  have xl : ∀ᶠ s in 𝓝 t, Y (q.xCoord (γ s)) ≠ 0 →
      a (q.xCoord (γ s)) = f (q.xCoord (γ s)) * deriv id (q.xCoord (γ s)) / Y (q.xCoord (γ s)) := by
    have ex : (q.xCoord ∘ γ) t = r.val.1 := by rw [Function.comp_apply,e];rfl
    rw [← ex] at ea
    exact sm.continuousAt.eventually ea
  have ey' : (yCoord ∘ γ) t = r.val.2 := by rw [Function.comp_apply,e];rfl
  rw [← ey'] at l n
  refine ⟨sm,?_⟩
  filter_upwards [k,hv.continuousAt.eventually_ne n,hv.continuousAt.eventually l,xl]
    with s hs ns ls es _
  obtain ⟨z,ez⟩ := hs
  simp only [Function.comp_apply,ez,yCoord,Quintic.xCoord] at ns ls es
  change g (z.val.2 ^ 2) = z.val.2 at ls
  rw [z.property] at ls
  have eyz : Y z.val.1 = z.val.2 := ls
  rw [eyz] at es
  refine ⟨z,ez,ns,EventuallyEq.rfl,analyticAt_id,?_⟩
  rw [ez]
  exact es ns

theorem branch_inverse {F : ℂ → ℂ} {x : ℂ} (a : AnalyticAt ℂ F x)
    (d : deriv F x ≠ 0) (b : F x = 0) :
    ∃ X : ℂ → ℂ, AnalyticAt ℂ X 0 ∧ X 0 = x ∧ (∀ᶠ z in 𝓝 0, z^2 = F (X z)) ∧
      ∀ᶠ z in 𝓝 x, ∀ y : ℂ, y^2 = F z → X y = z := by
  obtain ⟨g,hg,l,r⟩ := Bolza.Geo.Natural.inverse a d
  let sqf := fun z : ℂ => z^2
  have w : sqf 0 = F x := by simp [sqf,b]
  rw [← w] at hg r
  have sq : AnalyticAt ℂ sqf 0 := analyticAt_id.pow 2
  refine ⟨fun z => g (z^2),hg.comp sq,?_,?_,?_⟩
  · have k := l.self_of_nhds
    simpa [b] using k
  · exact (sq.continuousAt.eventually r).mono fun _ h => h.symm
  filter_upwards [l] with z hz y hy
  rw [hy,hz]

theorem finite_chart (hf : q.FirstKind f) (r : FinitePoint q) : Nonempty (Chart q f (some r)) := by
  by_cases n : r.val.2 = 0
  case neg => exact ordinary hf r n
  have h : q.f r.val.1 = 0 := by rw [← r.property,n];norm_num
  obtain ⟨X,aX,x0,eq,l⟩ := branch_inverse (q.analytic_f _) (q.simple _ h) h
  obtain ⟨a,ha,ea⟩ := hf.affine X id 0 aX analyticAt_id eq
  refine ⟨⟨yCoord,a,X,?_,?_,?_⟩⟩
  · simpa only [yCoord,n] using ha
  · intro z e hn
    cases Option.some.inj e
    exact (hn n).elim
  intro γ t k e
  obtain ⟨hx,hy,u⟩ := finite k r e
  have ey : (yCoord ∘ γ) t = 0 := by rw [Function.comp_apply,e];exact n
  have ex : (q.xCoord ∘ γ) t = r.val.1 := by rw [Function.comp_apply,e];rfl
  rw [← ex] at l
  have same : (q.xCoord ∘ γ) =ᶠ[𝓝 t] X ∘ yCoord ∘ γ := by
    filter_upwards [u,hx.continuousAt.eventually l] with s hs ls
    obtain ⟨z,ez⟩ := hs
    simp only [Function.comp_apply,ez,Quintic.xCoord,yCoord] at ls ⊢
    exact (ls _ z.property).symm
  rw [← ey] at aX ea
  refine ⟨hy,?_⟩
  filter_upwards [u,same.eventuallyEq_nhds,hy.continuousAt.eventually aX.eventually_analyticAt,
    hy.continuousAt.eventually ea] with s hs ts as ds ne
  obtain ⟨z,ez⟩ := hs
  have xe : z.val.1 = X z.val.2 := by
    simpa [ez,Quintic.xCoord,yCoord] using ts.eq_of_nhds
  have zn : z.val.2 ≠ 0 := by
    intro v
    have ze : z = r := Subtype.ext (Prod.ext (by rw [xe,v,x0]) (v.trans n.symm))
    exact ne (by rw [ez,ze])
  refine ⟨z,ez,zn,ts,as,?_⟩
  simp only [Function.comp_apply,e,ez,yCoord,id_eq,n] at ds ⊢
  rw [← xe] at ds
  exact ds zn

#print axioms finite_chart
end
end Bolza.Geo.Natural.PrimitiveChart
