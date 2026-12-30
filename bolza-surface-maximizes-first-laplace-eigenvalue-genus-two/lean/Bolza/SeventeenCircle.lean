import SixteenSheets
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Normalized arclength on the core

The quotient identifies exactly the integer translates. A half-open
fundamental interval retains one lift of each point, including the seam.
-/
namespace Bolza.Tube
open Set Topology
noncomputable section

abbrev Axis := AddCircle (1:ℝ)
def axis (r : ℝ) : Axis := (r : AddCircle (1:ℝ))

theorem axis_local : IsLocalHomeomorph axis :=
  AddCircle.isLocalHomeomorph_coe (1:ℝ)

theorem axis_onto : Function.Surjective axis := by
  intro x
  obtain ⟨r,_,hr⟩ := AddCircle.eq_coe_Ico x
  exact ⟨r,hr⟩

theorem axis_period (r t : ℝ) : axis r = axis t ↔ ∃ n : ℤ, r = t + (n:ℝ) := by
  rw [axis,axis,QuotientAddGroup.eq_iff_sub_mem,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,mul_one]
  exact exists_congr fun _ => by rw [eq_sub_iff_add_eq,add_comm,eq_comm]

theorem axis_bij : Set.BijOn axis (Set.Ico 0 1) Set.univ := by
  refine ⟨fun _ _ => mem_univ _,?_,fun y _ => AddCircle.eq_coe_Ico y⟩
  intro r hr t ht
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
    (by rwa [zero_add]) (by rwa [zero_add])).mp

#synth T2Space Axis
#synth CompactSpace Axis
#synth SecondCountableTopology Axis
#synth MeasurableSpace Axis
#synth BorelSpace Axis
#print axioms axis_local
#print axioms axis_onto
#print axioms axis_period
#print axioms axis_bij
end
end Bolza.Tube
