import HGramInd
import HCurve

/-! # The two elementary differentials

In the centered unit frame they have coefficients t/y and tx/y. The
orthonormalization is a constant linear combination of the sections,
so it preserves the holomorphic transformation law.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 23000

variable {X : Geo.Moduli}

structure RawCurve (M : Uniformized X) where
  meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z)
  t : M.Y.Curve → ℂ
  charts : AffineCharts M.cover M.Y.f M.Y.aff t
  exchange : Exchange M.cover M.Y.f M.Y.aff
  finite : ∀ u, M.Y.f u = 0 → Ramified M.cover M.Y.f M.Y.aff (fun z => u+z^2)
  infinity : Ramified M.cover M.Y.f M.Y.aff (fun z => (z^2)⁻¹)
  raw : Fin 2 → OneForm M.centered
  values : ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 → ∀ i,
    (raw i).value (M.Y.aff (z,w)) = t (M.Y.aff (z,w)) * (if i = 0 then 1 else z) / w

namespace RawCurve
variable {M : Uniformized X} (s : RawCurve M)

theorem mem (i : Fin 2) : MemLp (s.raw i).value 2 M.ν := by
  have h := ((s.raw i).jet_mem s.meas M.ν 0).mono_exponent (by exact le_top : (2 : ENNReal) ≤ ⊤)
  simpa only [show (s.raw i).jet 0 = (s.raw i).value from funext (s.raw i).jet_zero] using h

def combine (A : Frame) (i : Fin 2) : OneForm M.centered where
  value x := A i 0 * (s.raw 0).value x + A i 1 * (s.raw 1).value x
  measurable := ((s.raw 0).measurable.const_mul _).add ((s.raw 1).measurable.const_mul _)
  hol x := by
    have e : diskForm M.centered
        (fun y => A i 0 * (s.raw 0).value y + A i 1 * (s.raw 1).value y) x =
        fun z => A i 0 * diskForm M.centered (s.raw 0).value x z +
                 A i 1 * diskForm M.centered (s.raw 1).value x z := by
      funext z
      simp only [diskForm]
      ring
    rw [e]
    intro z hz
    exact (analyticAt_const.mul ((s.raw 0).hol x z hz)).add
      (analyticAt_const.mul ((s.raw 1).hol x z hz))

theorem combine_value (A : Frame) (z w : ℂ) (h : w^2 = M.Y.f z) (n : w ≠ 0) (i : Fin 2) :
    (s.combine A i).value (M.Y.aff (z,w)) = s.t (M.Y.aff (z,w)) * (A i 0 + A i 1*z) / w := by
  simp only [combine,s.values z w h n,if_true,if_neg (by decide : (1:Fin 2) ≠ 0)]
  ring

def Orthonormal (A : Frame) : Prop :=
  ∀ c : Fin 2 → ℂ, (∫ x, ‖∑ i, c i * (∑ j, A i j * (s.raw j).value x)‖^2 ∂M.ν) =
      ∑ i, ‖c i‖^2

theorem combine_iso (A : Frame) (orth : s.Orthonormal A) (v : Pair ℂ) :
    mass v = ∫ x, ‖contract (vec ((s.combine A 0).value x)
      ((s.combine A 1).value x)) id v‖^2 ∂M.ν := by
  have r := orth (fun i => if i = 0 then v false else v true)
  simp only [Fin.sum_univ_two,if_true,if_neg (by decide : (1:Fin 2) ≠ 0)] at r
  change ‖v false‖^2 + ‖v true‖^2 =
    ∫ x, ‖(s.combine A 0).value x * v false + (s.combine A 1).value x * v true‖^2 ∂M.ν
  rw [← r]
  apply integral_congr_ae
  filter_upwards with x
  simp only [combine,mul_comm (v false),mul_comm (v true)]

#print axioms combine_iso
end RawCurve
end
end Bolza.Crossing
