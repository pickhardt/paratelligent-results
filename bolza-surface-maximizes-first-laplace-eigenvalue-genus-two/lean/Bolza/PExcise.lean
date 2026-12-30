import PLaurent
import PCut
import PFiEscape
import PPeriods

/-! # Meromorphic de Rham comparison from the smooth case

Given a cycle and the four reference cycles, take the transition annulus
far enough out to miss all five. The corrected form is locally exact at
every point, even the pole, and has the same five integrals. The four
reference integrals fix the period vector independently of the annulus.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge PeriodSym.Curve GeoProducts InfinityChart
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000

namespace Pole
variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {f : Diff}

theorem excision (hp : LocalParameter p q) (hf : Regular f) (a : Series p f) (R : ℝ) :
    ∃ α : TangentForm, LocallyExact (fun _ => 1) α ∧
      ∀ r : Point, P (abscissa r) ≠ 0 → ‖abscissa r‖ ≤ R →
        ∀ v : ℂ, α r v = v * f (abscissa r) (ordinate r) := by
  obtain ⟨F,prim⟩ := a.primitive
  obtain ⟨A,ha,good⟩ := large_patch hp prim
  let L := max A R + 1
  have small : A < L := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have bound : R < L := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  let d : ContDiffBump (0:ℂ) := ⟨L,L+1,ha.trans small,lt_add_one _⟩
  let w := cut d (lift q F)
  have inside : A < d.rIn := small
  refine ⟨corrected f w,?_,fun r hr h => unchanged f r hr (h.trans_lt bound)⟩
  intro g
  simp only [Real.sqrt_one, Complex.ofReal_one, one_mul]
  by_cases e : g.point g.t = none
  · exact infty_exact _ d.rOut (vanish ha good inside) g e
  · exact finite_exact f hf w (cut_smooth ha good inside) g e

#print axioms excision
end Pole

theorem PeriodFrame.meromorphic (a : PeriodFrame) (ex : DeRhamExact a.hom)
    (p : ℂ → ℂ × ℂ) (q : ℂ × ℂ → ℂ) (hp : LocalParameter p q)
    (f : Diff) (hf : Regular f) (series : Nonempty (Series p f)) :
    ∃ z, HasPeriods a.hom f z := by
  obtain ⟨u⟩ := series
  exact a.pole_periods ex f (Pole.excision hp hf u)

#print axioms PeriodFrame.meromorphic
end
end Bolza.Geo
