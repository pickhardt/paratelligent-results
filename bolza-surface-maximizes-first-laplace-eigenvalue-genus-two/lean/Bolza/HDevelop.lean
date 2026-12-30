import HProjective
import EighteenBranchAtlas

/-! # Fractional transitions on the projected disk charts -/
namespace Bolza.Crossing
open Filter Topology Metric Tube Poincare.Center Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {f : ℂ → ℂ}
    {L : ℂ × ℂ → X}

theorem related (c : Centered p) (e : Exchange p f L)
    {U V x y Y : ℂ → ℂ} {z : ℂ} {o : X}
    (hu : ContinuousAt U z) (hv : ContinuousAt V z) (u0 : U z ∈ ball (0:ℂ) 1) (v0 : V z = 0)
    (hy : ContinuousAt y z) (hY : ContinuousAt Y z) (n : y z ≠ 0)
    (s : ∀ᶠ w in 𝓝 z, y w^2 = f (x w)) (t : ∀ᶠ w in 𝓝 z, Y w^2 = f (x w))
    (a : ∀ᶠ w in 𝓝 z, p o (U w) = L (x w, y w))
    (b : ∀ᶠ w in 𝓝 z, p (L (x z, Y z)) (V w) = L (x w, Y w)) :
    ∃ g : Fractional, g.c*U z+g.d ≠ 0 ∧ V =ᶠ[𝓝 z] g.act ∘ U := by
  let W := transition c o (U z) ∘ U
  have w : ContinuousAt W z := (transition_diff c o u0 u0).continuousAt.comp hu
  have l : ∀ᶠ q in 𝓝 z, p (L (x z,y z)) (W q) = L (x q,y q) := by
    rw [← a.self_of_nhds]
    filter_upwards [a,hu (isOpen_ball.mem_nhds u0)] with q h j
    exact (Poincare.Center.change c o u0 j).trans h
  obtain ⟨r,d,k⟩ := compare_sheet c e w hv (shift_zero _ _) v0 hy hY n s t l b
  obtain ⟨g,act,j⟩ := Fractional.turn u0 (show ‖r * phase c o (U z)‖ = 1 by
    rw [norm_mul,d,unit c o u0,one_mul])
  refine ⟨g,j,?_⟩
  filter_upwards [k] with q h
  simp only [h,Function.comp_apply,act,W,transition,shift,mul_assoc]

theorem reverse_related {U V : ℂ → ℂ} {z : ℂ} (h : ContinuousAt U z)
    (e : ∃ g : Fractional, g.c*U z+g.d ≠ 0 ∧ V =ᶠ[𝓝 z] g.act ∘ U) :
    ∃ g : Fractional, g.c*V z+g.d ≠ 0 ∧ U =ᶠ[𝓝 z] g.act ∘ V := by
  obtain ⟨g,d,k⟩ := e
  refine ⟨g.reverse,?_,?_⟩
  · rw [k.self_of_nhds]; exact (g.reverse_at d).1
  filter_upwards [k,((continuousAt_const.mul h).add continuousAt_const).eventually_ne d] with w a b
  rw [Function.comp_apply,a]
  exact (g.reverse_at b).2.symm

/-- Local lift in the parameter t at a ramification point. No relation to
the chosen regular coordinates is part of this hypothesis. -/
def Ramified (p : X → ℂ → X) (f : ℂ → ℂ) (L : ℂ × ℂ → X) (x : ℂ → ℂ) : Prop :=
  ∃ (o : X) (U y : ℂ → ℂ), AnalyticAt ℂ U 0 ∧ U 0 = 0 ∧ deriv U 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ContinuousAt x t ∧ ContinuousAt y t ∧ y t ≠ 0 ∧
      y t^2 = f (x t) ∧ p o (U t) = L (x t,y t)

structure BranchLifts (p : X → ℂ → X) (f : ℂ → ℂ) (L : ℂ × ℂ → X) where
  Z : ℂ → ℂ → ℂ
  y : ℂ → ℂ → ℂ
  regular : ∀ z, f z ≠ 0 → AnalyticAt ℂ (Z z) z ∧ Z z z = 0 ∧ deriv (Z z) z ≠ 0 ∧
    AnalyticAt ℂ (y z) z ∧ (∀ᶠ u in 𝓝 z, y z u ^ 2 = f u) ∧
    ∀ᶠ u in 𝓝 z, p (L (z,y z z)) (Z z u) = L (u,y z u)

omit [TopologicalSpace X] in
theorem AffineCharts.lifts {t : X → ℂ} (h : AffineCharts p f L t) :
    Nonempty (BranchLifts p f L) := by
  have one (z : ℂ) : ∃ Z y : ℂ → ℂ, f z ≠ 0 →
      AnalyticAt ℂ Z z ∧ Z z = 0 ∧ deriv Z z ≠ 0 ∧ AnalyticAt ℂ y z ∧
      (∀ᶠ u in 𝓝 z, y u ^ 2 = f u) ∧
      ∀ᶠ u in 𝓝 z, p (L (z,y z)) (Z u) = L (u,y u) := by
    by_cases a : f z = 0
    · exact ⟨id,id,fun n => (n a).elim⟩
    let w := f z ^ (1/2:ℂ)
    have e : w^2 = f z := by
      unfold w
      rw [← Complex.cpow_nat_mul,show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]
    have n : w ≠ 0 := by intro d; apply a; rw [← e,d]; norm_num
    obtain ⟨Z,y,r,s,j,_,b,v,g,u⟩ := h z w e n
    refine ⟨Z,y,fun _ => ⟨r,s,j,b,g,?_⟩⟩
    rwa [v]
  choose Z y R using one
  exact ⟨Z,y,R⟩

end
end Bolza.Crossing
