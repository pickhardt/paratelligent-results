import NineteenLocal
import NineteenLocalCompose
import NineteenJetPower

/-! # Cutoff jets from the radial coordinate of a neighboring disk

Off the two cutoff circles the function is either constant or the
explicit quintic. The chart terms below are applied almost everywhere. -/
namespace Bolza.Quasi.Lens
open Filter Topology Radial
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

namespace DiskMap
variable {Z : ℂ → ℂ} {z : ℂ} (d : DiskMap Z z)

theorem cutoff (R : ℂ →ₗᵢ[ℝ] ℂ) (axis : d.G = R ((1-‖z‖^2) • z)) (sep : ‖z‖^2 ≠ 0.17) :
    AtJet (fun p => weight (Z p)) ⟨weight z,first z R,second z⟩ := by
  have con := d.radial.1.continuousAt
  rcases lt_or_gt_of_ne sep with s|s
  · have eq : (fun p => weight (Z p)) =ᶠ[𝓝 0] (fun _ => 1) := by
      have lt : ‖Z 0‖^2 < 0.17 := by rw [d.center]; exact s
      filter_upwards [con.eventually (gt_mem_nhds lt)] with p hp
      have z' : param (Z p) = 0 := by
        unfold param
        apply max_eq_left
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.le) (by norm_num)
      norm_num [weight,z',quintic]
    have k : param z = 0 := max_eq_left
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr s.le) (by norm_num))
    have h := chartRules.congr eq.symm (AtJet.constant 1)
    norm_num [first,second,weight,k,d1,d2,quintic]
    exact h
  · have eq : (fun p => weight (Z p)) =ᶠ[𝓝 0] (ramp ∘ fun p => ‖Z p‖^2) := by
      have gt : 0.17 < ‖Z 0‖^2 := by rw [d.center]; exact s
      filter_upwards [con.eventually (lt_mem_nhds gt)] with p hp
      have z' : param (Z p) = (‖Z p‖^2-0.17)/0.06 := max_eq_right
        (div_nonneg (sub_nonneg.mpr hp.le) (by norm_num))
      simp only [weight,z',ramp,Function.comp_apply]
    have k : param z = (‖z‖^2-0.17)/0.06 := max_eq_right
      (div_nonneg (sub_nonneg.mpr s.le) (by norm_num))
    have r := chartRules.congr eq.symm (d.radial.compose ramp_smooth ramp_deriv ramp₁_deriv)
    rw [axis,R.norm_map] at r
    convert r using 1
    simp only [Jet.mk.injEq,weight,first,second,k,ramp,ramp₁,ramp₂,true_and]
    ring
end DiskMap

theorem absentJet (t : Family) : AtJet (fun _ => 0) (cutoffJet (side t none)) := by
  change AtJet _ ⟨weight edge,0,0⟩
  rw [boundary]
  exact AtJet.constant 0

#print axioms DiskMap.cutoff
#print axioms absentJet
end
end Bolza.Quasi.Lens
