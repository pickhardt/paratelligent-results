import HAffine

/-! Recover the identity of germs from values of a one-form. At a
nearby point the inverse coordinate need not equal the original one.
The centered transition determines its derivative. -/
namespace Bolza.Crossing
open MeasureTheory Filter Topology Metric Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)

include c in
theorem compare_inverse (x : X) {U V : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ U z)
    (k : AnalyticAt ℂ V z) (b : U z ∈ ball (0:ℂ) 1) (v : V z = 0)
    (eq : ∀ᶠ w in 𝓝 z, p (p x (U z)) (V w) = p x (U w)) :
    deriv V z = deriv (transition c x (U z)) (U z) * deriv U z := by
  obtain ⟨e,a,d⟩ := c.op (p x (U z))
  have inj : Set.InjOn (p (p x (U z))) e.source := d ▸ e.injOn
  have o := e.open_source.mem_nhds a
  have g := (transition_diff c x b b).hasDerivAt.comp z h.differentiableAt.hasDerivAt
  apply HasDerivAt.deriv
  apply g.congr_of_eventuallyEq
  have s : ∀ᶠ w in 𝓝 z, V w ∈ e.source :=
    k.continuousAt.preimage_mem_nhds (by rwa [v])
  have t : ∀ᶠ w in 𝓝 z, transition c x (U z) (U w) ∈ e.source :=
    g.continuousAt.preimage_mem_nhds (by rw [Function.comp_apply,transition,shift_zero]; exact o)
  filter_upwards [s,t,eq,h.continuousAt (isOpen_ball.mem_nhds b)] with w r l m i
  exact inj r l (m.trans (Poincare.Center.change c x b i).symm)

theorem equal_branch {Y y f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Y z)
    (k : AnalyticAt ℂ y z) (n : y z ≠ 0) (v : Y z = y z)
    (a : ∀ᶠ w in 𝓝 z, Y w ^ 2 = f w) (b : ∀ᶠ w in 𝓝 z, y w ^ 2 = f w) :
    Y =ᶠ[𝓝 z] y := by
  have d : Y z + y z ≠ 0 := by rw [v,← two_mul]; exact mul_ne_zero two_ne_zero n
  filter_upwards [a,b,(h.continuousAt.add k.continuousAt).eventually_ne d] with w i j e
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (Y w - y w) * (Y w + y w) = 0 by rw [mul_comm,← sq_sub_sq,i,j,sub_self])).resolve_right e)

variable [MeasurableSpace X] {c}
def AffineCharts (p : X → ℂ → X) (f : ℂ → ℂ) (L : ℂ × ℂ → X) (t : X → ℂ) : Prop :=
  ∀ z w : ℂ, w^2 = f z → w ≠ 0 → ∃ Z y : ℂ → ℂ,
    AnalyticAt ℂ Z z ∧ Z z = 0 ∧ deriv Z z ≠ 0 ∧ t (L (z,w)) = (2 * deriv Z z)⁻¹ ∧
    AnalyticAt ℂ y z ∧ y z = w ∧ (∀ᶠ q in 𝓝 z, y q^2 = f q) ∧
    ∀ᶠ q in 𝓝 z, p (L (z,w)) (Z q) = L (q, y q)

theorem read_form (a : Fin 2 → OneForm c) (A : Matrix (Fin 2) (Fin 2) ℂ)
    {f : ℂ → ℂ} {L : ℂ × ℂ → X} {t : X → ℂ}
    (charts : AffineCharts p f L t)
    (values : ∀ z w : ℂ, w^2 = f z → w ≠ 0 → ∀ i,
      (a i).value (L (z,w)) = t (L (z,w)) * (A i 0 + A i 1*z) / w)
    {x : X} {Z y : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ Z z) (b : Z z = 0)
    (k : AnalyticAt ℂ y z) (m : y z ≠ 0)
    (s : ∀ᶠ q in 𝓝 z, y q^2 = f q)
    (l : ∀ᶠ q in 𝓝 z, p x (Z q) = L (q,y q)) :
    AffineExpression a A x Z y z := by
  intro i
  have inner : ∀ᶠ u in 𝓝 z, Z u ∈ ball (0:ℂ) 1 :=
    h.continuousAt (isOpen_ball.mem_nhds (by rw [b]; exact mem_ball_self one_pos))
  filter_upwards [inner,s,k.continuousAt.eventually_ne m,h.eventually_analyticAt,
    k.eventually_analyticAt,s.eventually_nhds,l.eventually_nhds] with u q e n h' k' s' l'
  obtain ⟨V,Y,v,r,d,w,j,iY,g,loc⟩ := charts u (y u) e n
  have comp := compare_inverse c x h' v q r (by
    rw [l'.self_of_nhds]
    filter_upwards [equal_branch j k' n iY g s',loc,l'] with x eq eq' eq''
    rw [eq',eq,eq''])
  have v' := values u (y u) e n i
  rw [diskForm,l'.self_of_nhds,v',w]
  have r' : deriv (transition c x (Z u)) (Z u) * deriv Z u = deriv V u := comp.symm
  calc
    _ = (A i 0 + A i 1*u) / y u := by ring
    _ = _ := by
      symm
      rw [show ∀ a b d e : ℂ, 2*a*(b*(d⁻¹*e/y u)) = (2*(b*a))*d⁻¹*(e/y u) from
        fun _ _ _ _ => by ring,r',mul_inv_cancel₀ (mul_ne_zero two_ne_zero d),one_mul]
end
end Bolza.Crossing
