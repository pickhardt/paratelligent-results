import RCoArea
import RPaDeriv
import RCut

/-! # Smooth replacement preserving periods and the boundary pairing

The radial excision keeps the meromorphic differential on any prescribed
bounded affine set. Its wedge product with a holomorphic differential is
supported on the chosen annulus. There the antiholomorphic chain rule
and the area substitution identify its integral with the boundary term.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Quintic Filter Topology InfinityChart
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 16000

theorem annular_excision {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ}
    (h : LocalParameter p q) {g : Diff} (hg : Regular g) (m : Series p g)
    (i : Fin 2) {F : ℂ → ℂ}
    (df : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential p (monic i.val) t) t)
    {C : ℂ} (circle : ∀ᶠ r in 𝓝[>] (0:ℝ), (∮ t in C((0:ℂ),r), F t * differential p g t) = C)
    (R : ℝ) :
    ∃ α : TangentForm, LocallyExact (fun _ => 1) α ∧
      (∀ r : Point, P (abscissa r) ≠ 0 → ‖abscissa r‖ ≤ R →
        ∀ v, α r v = v * g (abscissa r) (ordinate r)) ∧
      (sheetInt (integrand i α) → total (integrand i α) = C) := by
  obtain ⟨G,prim⟩ := m.primitive
  obtain ⟨ε,he,convert_area⟩ := small_area (g:=g) (G:=G) (F:=F) (C:=C) h prim i df circle
  obtain ⟨d,α,size,closed,unchanged_on,support,rule⟩ := radial_excision h hg prim R ε he
  refine ⟨α,closed,unchanged_on,convert_area d α size support ?_⟩
  intro t ht nt an eq
  let r := basePoint (base.aff (affineX p t,affineY p t))
  have ex : abscissa r = affineX p t := by
    unfold r
    rw [basePoint_aff (affineX p t,affineY p t) eq]; rfl
  have ey : ordinate r = affineY p t := by
    unfold r
    rw [basePoint_aff (affineX p t,affineY p t) eq]; rfl
  exact anti_chain α r d G t (deriv (affineX p) t) (g (abscissa r) (ordinate r)) nt an (rule t ht r ex ey)

#print axioms annular_excision
end
end Bolza.Geo.Pole
