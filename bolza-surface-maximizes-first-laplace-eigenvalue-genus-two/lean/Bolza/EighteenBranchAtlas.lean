import EighteenBranchMobius

/-! # The projective connection of a family of local coordinates

An atlas specifies regular germs on the complement of the branch
values. The only compatibility imposed on different lifts is that
they are related by fractional linear transformations.
-/
namespace Bolza.Projective
open Filter Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- A regular coordinate in the parameter t, compatible with the
chosen punctured germs after the substitution z = x(t). -/
def OverBranch (P : ℂ → ℂ) (Z : ℂ → ℂ → ℂ) (x : ℂ → ℂ) : Prop :=
  ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ deriv U 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), P (x t) ≠ 0 ∧ ∃ g : Fractional,
      g.c * Z (x t) (x t) + g.d ≠ 0 ∧ U =ᶠ[𝓝 t] (g.act ∘ Z (x t)) ∘ x

structure GermAtlas (P : ℂ → ℂ) where
  Z : ℂ → ℂ → ℂ
  hol : ∀ z, P z ≠ 0 → AnalyticAt ℂ (Z z) z
  regular : ∀ z, P z ≠ 0 → deriv (Z z) z ≠ 0
  overlap : ∀ z, P z ≠ 0 → ∀ᶠ q in 𝓝 z, ∃ g : Fractional,
    g.c * Z z q + g.d ≠ 0 ∧ Z q =ᶠ[𝓝 q] g.act ∘ Z z
  finite : ∀ a, P a = 0 → OverBranch P Z (fun t => a+t^2)
  infinity : OverBranch P Z (fun t => (t^2)⁻¹)

namespace GermAtlas
variable {P : ℂ → ℂ} (A : GermAtlas P)

def S (z : ℂ) := schwarz (A.Z z) z

theorem local_eq (z : ℂ) (h : P z ≠ 0) : A.S =ᶠ[𝓝 z] schwarz (A.Z z) := by
  have a := A.hol z h
  filter_upwards [A.overlap z h,a.eventually_analyticAt,
    a.deriv.continuousAt.eventually_ne (A.regular z h)] with q k aq nq
  obtain ⟨g,hg,e⟩ := k
  exact g.invariant e aq nq hg

/-- A different lift gives the same connection throughout a neighborhood. -/
theorem consistent (z : ℂ) (h : P z ≠ 0) {U : ℂ → ℂ} (g : Fractional)
    (nz : g.c*A.Z z z + g.d ≠ 0) (e : U =ᶠ[𝓝 z] g.act ∘ A.Z z) :
    A.S =ᶠ[𝓝 z] schwarz U := by
  have a := A.hol z h
  have c : ContinuousAt (fun q => g.c*A.Z z q + g.d) z := by
    have v := a.continuousAt
    fun_prop
  apply (A.local_eq z h).trans
  filter_upwards [a.eventually_analyticAt, a.deriv.continuousAt.eventually_ne (A.regular z h),
    c.eventually_ne nz, eventually_eventually_nhds.mpr e] with q aq nq hg eq
  exact (g.invariant (Z:=U) (z:=A.Z z) (t:=q) eq aq nq hg).symm

theorem lift {x : ℂ → ℂ} (h : OverBranch P A.Z x) : LiftedParameter A.S x := by
  obtain ⟨U,a,b,k⟩ := h
  refine ⟨U,a,b,?_⟩
  filter_upwards [k] with t u
  obtain ⟨hz,g,hg,e⟩ := u
  exact ⟨A.Z (x t),g,A.hol _ hz,A.regular _ hz,hg,e,rfl⟩

theorem charts : BranchCharts A.S P :=
  BranchCharts.of_lifts (fun a ha => A.lift (A.finite a ha)) (A.lift A.infinity)

#print axioms consistent
#print axioms charts
end GermAtlas
end
end Bolza.Projective
