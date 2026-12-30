import NineteenLocalPatch
import NineteenJet

/-! # The actual normalized sum on a neighborhood in the surface chart

The polynomial and cutoff data are all on the individual charts. The
differentiated equation for the glued function follows from its value
on a neighborhood. A neighboring cutoff is permitted to be identically
zero. -/
namespace Bolza.Quasi.Lens
open Filter Topology Radial
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

structure Pieces (t : Family) where
  l : Local
  P : ℂ → ℝ
  U : ℂ → ℝ
  V : ℂ → ℝ
  A : ℂ → ℝ
  B : ℂ → ℝ
  p : ContDiffAt ℝ 2 P 0
  u : ContDiffAt ℝ 2 U 0
  v : ContDiffAt ℝ 2 V 0
  cutoffA : AtJet A (cutoffJet (l.a t))
  cutoffB : AtJet B (cutoffJet (l.b t))
  matchPolynomials : Agreement t l (chartJet P) (chartJet U) (chartJet V)

variable {t : Family} {raw : ℝ} {F : ℂ → ℝ}

namespace Pieces
variable (q : Pieces t)
def den (z : ℂ) := 1+(q.A z + q.B z)
def num (z : ℂ) := q.P z + (q.A z * q.U z + q.B z * q.V z)

theorem den_pos : 0 < q.den 0 := by
  rw [den,chartRules.value q.cutoffA,chartRules.value q.cutoffB]
  exact q.l.pos t

theorem den_smooth : ContDiffAt ℝ 2 q.den 0 :=
  contDiffAt_const.add (q.cutoffA.1.add q.cutoffB.1)

theorem smooth : ContDiffAt ℝ 2 (fun z => q.num z / q.den z) 0 :=
  (q.p.add ((q.cutoffA.1.mul q.u).add (q.cutoffB.1.mul q.v))).div
    q.den_smooth q.den_pos.ne'

theorem balance (h : F =ᶠ[𝓝 0] fun z => q.num z / q.den z) (j : AtJet F (chartJet F)) :
    Balance (chartJet F) (chartJet q.P) (cutoffJet (q.l.a t)) (cutoffJet (q.l.b t))
      (chartJet q.U) (chartJet q.V) :=
  chartRules.balance j (AtJet.ofSmooth q.p) q.cutoffA q.cutoffB
    (AtJet.ofSmooth q.u) (AtJet.ofSmooth q.v) h (q.den_smooth.continuousAt.eventually_ne q.den_pos.ne')

end Pieces

def Glued (t : Family) (raw : ℝ) (F : ℂ → ℝ) : Prop :=
  ∃ q : Pieces t, raw = q.P 0 ∧ F =ᶠ[𝓝 0] fun z => q.num z / q.den z

namespace Glued

theorem smooth (a : Glued t raw F) : ContDiffAt ℝ 2 F 0 := by
  obtain ⟨q,_,h⟩ := a
  exact q.smooth.congr_of_eventuallyEq h

theorem data (a : Glued t raw F) (j : AtJet F (chartJet F)) :
    ∃ l : Local, raw = l.e₀.raw t l.p ∧ F 0 = l.e₀.raw t l.p + l.diff t ∧
      (chartJet F).l - eigen t.idx * F 0 = l.defect t := by
  obtain ⟨q,r,h⟩ := a
  have b := q.balance h j
  exact ⟨q.l,r.trans q.matchPolynomials.center,q.matchPolynomials.value b,q.matchPolynomials.defect b⟩

#print axioms smooth
#print axioms data
end Glued
end
end Bolza.Quasi.Lens
