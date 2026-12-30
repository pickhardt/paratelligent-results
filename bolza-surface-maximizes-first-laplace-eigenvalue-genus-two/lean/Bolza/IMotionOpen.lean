import IMotionPoints

/-! Gluing topology of the quintic family.

A subset is open if and only if both chart preimages are open.
To show that the images of chart opens are themselves open, pull
each back through the other chart. On the overlap this pullback
uses precisely (x,y) ↦ (1/x,y/x³), continuous away from x = 0. -/
namespace Bolza.Geo.WideFamily
open PC.Wide PC.Wide.Parameters TwoCharts Set Filter Topology
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 10000
set_option Elab.async false

variable (a : Parameters)

def first (u : points WDisk a.poly) : Total a := affine a u.val
def second (u : points WDisk a.reciprocalFamily) : Total a := infinity a u.val

instance topology : TopologicalSpace (Total a) :=
  TopologicalSpace.coinduced (first a) inferInstance ⊔
  TopologicalSpace.coinduced (second a) inferInstance

theorem open_iff (U : Set (Total a)) :
    IsOpen U ↔ IsOpen (first a ⁻¹' U) ∧ IsOpen (second a ⁻¹' U) := Iff.rfl

theorem first_continuous : Continuous (first a) :=
  continuous_def.mpr (fun U hU => ((open_iff _ U).mp hU).1)

theorem second_continuous : Continuous (second a) :=
  continuous_def.mpr (fun U hU => ((open_iff _ U).mp hU).2)

theorem proj_continuous : Continuous (proj a) := by
  have first_eq : proj a ∘ first a = fun u => u.val.1 := funext fun u => affine_proj a u.val
  have second_eq : proj a ∘ second a = fun u => u.val.1 := funext fun u => infinity_proj a u.val
  apply continuous_def.mpr
  intro U hU
  rw [open_iff,← preimage_comp,← preimage_comp,first_eq,second_eq]
  exact ⟨hU.preimage (continuous_fst.comp continuous_subtype_val),
    hU.preimage (continuous_fst.comp continuous_subtype_val)⟩

theorem first_injective : Function.Injective (first a) :=
  fun u v e => Subtype.ext (affine_inj a u.property v.property e)

theorem second_injective : Function.Injective (second a) :=
  fun u v e => Subtype.ext (infinity_inj a u.property v.property e)

private theorem cross_open {p q : Equation}
    {A : points WDisk p → Total a} {B : points WDisk q → Total a}
    (inj : Function.Injective A)
    (nonzero : ∀ u v, A u = B v → v.val.2.1 ≠ 0)
    (convert : ∀ v : points WDisk q, v.val.2.1 ≠ 0 →
      ∃ u : points WDisk p, u.val = change v.val ∧ A u = B v)
    {U : Set (points WDisk p)} (hU : IsOpen U) : IsOpen (B ⁻¹' (A '' U)) := by
  obtain ⟨S,hS,rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  intro v hv
  obtain ⟨u,hu,e⟩ := hv
  have nz := nonzero u v e
  obtain ⟨u',he,eq⟩ := convert v nz
  have hvS : change v.val ∈ S := by
    rw [← he,inj (eq.trans e.symm)]
    exact hu
  have hx : ContinuousAt (fun w : points WDisk q => w.val.2.1) v :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  have hy : ContinuousAt (fun w : points WDisk q => w.val.2.2) v :=
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  have hz : ContinuousAt (fun w : points WDisk q => w.val.1) v :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hc : ContinuousAt (fun w : points WDisk q => change w.val) v :=
    hz.prodMk ((hx.inv₀ nz).prodMk (hy.div (hx.pow 3) (pow_ne_zero 3 nz)))
  filter_upwards [hx.eventually_ne nz,hc.preimage_mem_nhds (hS.mem_nhds hvS)] with w hw hwS
  obtain ⟨t,et,eqt⟩ := convert w hw
  exact ⟨t,show t.val ∈ S by rw [et]; exact hwS,eqt⟩

theorem first_open : OpenChart a.poly (affine a) := by
  change IsOpenEmbedding (first a)
  refine .of_continuous_injective_isOpenMap (first_continuous a) (first_injective a) ?_
  intro U hU
  rw [open_iff,(first_injective a).preimage_image]
  refine ⟨hU,cross_open a (first_injective a) ?_ ?_ hU⟩
  · exact fun u v e => (overlap a u.val u.property v.val v.property e).2
  · intro v h
    exact ⟨⟨change v.val,to_first a _ v.property h⟩,rfl,(from_second a _ h).symm⟩

theorem second_open : OpenChart a.reciprocalFamily (infinity a) := by
  change IsOpenEmbedding (second a)
  refine .of_continuous_injective_isOpenMap (second_continuous a) (second_injective a) ?_
  intro U hU
  rw [open_iff,(second_injective a).preimage_image]
  refine ⟨cross_open a (second_injective a) ?_ ?_ hU,hU⟩
  · exact fun u v e => (overlap a v.val v.property u.val u.property e.symm).1
  · intro v h
    exact ⟨⟨change v.val,to_second a _ v.property h⟩,rfl,(from_first a _ h).symm⟩

def cover : a.Cover (fun z : WDisk => (z:ℂ)) (Total a) where
  π := proj a
  cont := proj_continuous a
  affine := affine a
  infinity := infinity a
  affine_cont := continuousOn_iff_continuous_restrict.mpr (first_continuous a)
  infinity_cont := continuousOn_iff_continuous_restrict.mpr (second_continuous a)
  affine_proj u _ := affine_proj a u
  infinity_proj u _ := infinity_proj a u
  glue b x y h _ := from_first a (b,x,y) h
  cover := covered a

#print axioms first_open
#print axioms second_open
#print axioms cover
end
end Bolza.Geo.WideFamily
