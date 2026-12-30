import HOrdinary
import HFirstKind

/-! # Pullback of a differential of the first kind

The covering map has analytic coordinates in one of the two algebraic
charts. At the exceptional points the extension comes from regularity
of the differential in the corresponding chart.
-/
namespace Bolza.Crossing
open Filter Topology Metric Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 21000

variable {X : Geo.Moduli} (M : Uniformized X)

def AlgebraicDisks : Prop := ∀ o,
    (∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = M.Y.f (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), M.cover o r = M.Y.aff (u r,v r)) ∨
    (∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = 0 ∧
      (∀ᶠ r in 𝓝 (0:ℂ), v r ^ 2 = M.Y.rev (u r)) ∧
      ∀ᶠ r in 𝓝 (0:ℂ), M.cover o r = M.Y.inf (u r,v r))

def ReadsForm (t : M.Y.Curve → ℂ) (f : ℂ → ℂ) (o : M.Y.Curve) (w g : ℂ) : Prop :=
  ∀ a b, b^2 = M.Y.f a → b ≠ 0 → M.cover o w = M.Y.aff (a,b) →
    g = deriv (transition M.centered o w) w * (t (M.Y.aff (a,b)) * f a / b)

variable {M} {t : M.Y.Curve → ℂ}
    (charts : AffineCharts M.cover M.Y.f M.Y.aff t)

include charts in
theorem reads_affine (o : M.Y.Curve) {w : ℂ} (h : w ∈ ball (0:ℂ) 1)
    {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u w) (hv : AnalyticAt ℂ v w)
    (eq : ∀ᶠ r in 𝓝 w, v r ^ 2 = M.Y.f (u r))
    (loc : ∀ᶠ r in 𝓝 w, M.cover o r = M.Y.aff (u r,v r))
    {f : ℂ → ℂ} {g : ℂ} (val : v w ≠ 0 → g = f (u w) * deriv u w / v w) :
    ReadsForm M t f o w (g/2) := by
  intro a b p n e
  have agree := loc.self_of_nhds.symm.trans e
  rw [M.Y.aff_eq _ eq.self_of_nhds,M.Y.aff_eq _ p] at agree
  have coord := congrArg Subtype.val (Option.some.inj agree)
  obtain rfl : u w = a := congrArg Prod.fst coord
  obtain rfl : v w = b := congrArg Prod.snd coord
  have d := disk_coefficient charts o h hu hv n eq loc
  rw [val n,← mul_div_assoc,← mul_assoc, d]
  ring

include charts in
theorem pull_first {f : ℂ → ℂ} (first : M.Y.FirstKind f) (l : AlgebraicDisks M) (o : M.Y.Curve) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ w in 𝓝 (0:ℂ), ReadsForm M t f o w (g w) := by
  rcases l o with ⟨u,v,a,b,e,p⟩ | ⟨u,v,a,b,z,e,p⟩
  · obtain ⟨g,k,r⟩ := first.affine u v 0 a b e
    refine ⟨fun w => g w / 2,k.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0),?_⟩
    filter_upwards [a.eventually_analyticAt,b.eventually_analyticAt,e.eventually_nhds,
      p.eventually_nhds,r,ball_mem_nhds (0:ℂ) one_pos] with w i j S P V h
    exact reads_affine charts o h i j S P V
  · obtain ⟨g,k,r⟩ := first.infinity u v 0 a b e z
    refine ⟨fun w => g w / 2,k.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0),?_⟩
    filter_upwards [a.eventually_analyticAt,b.eventually_analyticAt,e.eventually_nhds,
      p.eventually_nhds,r,ball_mem_nhds (0:ℂ) one_pos] with w i j S P V h
    by_cases n : u w = 0
    · intro x y q _ r
      have eq := P.self_of_nhds.symm.trans r
      simp [Geo.Quintic.inf,n,M.Y.aff_eq (x,y) q] at eq
    have N := i.continuousAt.eventually_ne n
    apply reads_affine charts o h (u:=fun r => 1 / u r) (v:=fun r => v r / u r^3) (analyticAt_const.div i n : AnalyticAt ℂ (fun r => 1 / u r) w)
      (j.div (i.pow 3) (pow_ne_zero _ n))
    · filter_upwards [S,N] with y r m
      rw [div_pow,r,Geo.Quintic.rev,one_div]
      field_simp
      ring
    · filter_upwards [P,N] with y r m
      rw [r,Geo.Quintic.inf,if_neg m,one_div]
    · intro nz
      exact V (fun e => nz (by rw [e,zero_div])) n

#print axioms pull_first
end
end Bolza.Crossing
