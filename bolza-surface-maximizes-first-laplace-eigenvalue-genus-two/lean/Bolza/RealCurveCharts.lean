import RealCurveTopology

/-! The two affine models are open charts in the canonical topology.
The same involutive coordinate change computes both transitions. -/
namespace Bolza.Geo.Quintic
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def invertChart (p : ℂ × ℂ) := (p.1⁻¹,p.2/p.1^3)

theorem invert_twice (p : ℂ × ℂ) (h : p.1 ≠ 0) : invertChart (invertChart p) = p := by
  simp only [invertChart,inv_inv,show p.2/p.1^3/(p.1⁻¹)^3 = p.2 by field_simp]

variable (q : Quintic)

theorem front_some (u : locusOf q.f) : q.front u = some u :=
  q.aff_eq _ u.property

theorem front_injective : Function.Injective q.front := by
  intro u v e
  rw [front_some,front_some] at e
  exact Option.some.inj e

theorem forward_chart (u : locusOf q.f) (h : u.val.1 ≠ 0) :
    ∃ v : locusOf q.rev, v.val = invertChart u.val ∧ q.back v = q.front u := by
  have hu : u.val.2^2 = q.f u.val.1 := u.property
  have hv : invertChart u.val ∈ locusOf q.rev := by
    change (u.val.2/u.val.1^3)^2 = q.rev u.val.1⁻¹
    rw [div_pow,hu,rev,inv_inv,inv_pow,← pow_mul]
    field_simp
  refine ⟨⟨_,hv⟩,rfl,?_⟩
  change q.inf (invertChart u.val) = q.aff u.val
  rw [inf,if_neg (show (invertChart u.val).1 ≠ 0 from inv_ne_zero h)]
  exact congrArg q.aff (invert_twice _ h)

theorem backward_chart (v : locusOf q.rev) (h : v.val.1 ≠ 0) :
    ∃ u : locusOf q.f, u.val = invertChart v.val ∧ q.front u = q.back v := by
  have hv : v.val.2^2 = v.val.1^6 * q.f v.val.1⁻¹ := v.property
  have hu : invertChart v.val ∈ locusOf q.f := by
    change (v.val.2/v.val.1^3)^2 = q.f v.val.1⁻¹
    rw [div_pow,hv,← pow_mul]
    field_simp
  refine ⟨⟨_,hu⟩,rfl,?_⟩
  change q.aff (invertChart v.val) = q.inf v.val
  rw [inf,if_neg h]
  rfl

theorem chart_overlap (u : locusOf q.f) (v : locusOf q.rev) (e : q.front u = q.back v) :
    u.val = invertChart v.val ∧ u.val.1 ≠ 0 ∧ v.val.1 ≠ 0 := by
  by_cases h : v.val.1 = 0
  · rw [front_some,back,inf,if_pos h] at e
    contradiction
  obtain ⟨w,hw,eq⟩ := q.backward_chart v h
  have hu : u.val = invertChart v.val :=
    (congrArg Subtype.val (q.front_injective (e.trans eq.symm))).trans hw
  exact ⟨hu,by rw [hu]; exact inv_ne_zero h,h⟩

theorem back_origin (v : locusOf q.rev) (h : v.val.1 = 0) : v.val = (0,0) := by
  have hv : v.val.2^2 = q.rev v.val.1 := v.property
  have hz : v.val.2^2 = 0 := by simpa [h,rev] using hv
  exact Prod.ext h (by by_contra k; exact pow_ne_zero 2 k hz)

theorem back_injective : Function.Injective q.back := by
  intro u v e
  by_cases h : u.val.1 = 0
  · have k : v.val.1 = 0 := by
      by_contra kv
      obtain ⟨w,_,eq⟩ := q.backward_chart v kv
      exact (q.chart_overlap w u (eq.trans e.symm)).2.2 h
    exact Subtype.ext ((q.back_origin u h).trans (q.back_origin v k).symm)
  obtain ⟨w,hw,eq⟩ := q.backward_chart u h
  obtain ⟨hv,_,k⟩ := q.chart_overlap w v (eq.trans e)
  have he := congrArg invertChart (hw.symm.trans hv)
  rw [invert_twice _ h,invert_twice _ k] at he
  exact Subtype.ext he

private theorem cross_open {f g : ℂ → ℂ} {X : Type}
    {A : locusOf f → X} {B : locusOf g → X}
    (inj : Function.Injective A) (nonzero : ∀ u v, A u = B v → v.val.1 ≠ 0)
    (convert : ∀ v : locusOf g, v.val.1 ≠ 0 →
      ∃ u : locusOf f, u.val = invertChart v.val ∧ A u = B v)
    {U : Set (locusOf f)} (hU : IsOpen U) : IsOpen (B ⁻¹' (A '' U)) := by
  obtain ⟨S,hS,rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  intro v hv
  obtain ⟨u,hu,e⟩ := hv
  have nz := nonzero u v e
  obtain ⟨u',he,eq⟩ := convert v nz
  have hvS : invertChart v.val ∈ S := by rw [← he,inj (eq.trans e.symm)]; exact hu
  have hx : ContinuousAt (fun w : locusOf g => w.val.1) v :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hy : ContinuousAt (fun w : locusOf g => w.val.2) v :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hc : ContinuousAt (fun w : locusOf g => invertChart w.val) v :=
    (hx.inv₀ nz).prodMk (hy.div (hx.pow 3) (pow_ne_zero 3 nz))
  filter_upwards [hx.eventually_ne nz,hc.preimage_mem_nhds (hS.mem_nhds hvS)] with w hw hwS
  obtain ⟨t,et,eqt⟩ := convert w hw
  exact ⟨t,show t.val ∈ S by rw [et]; exact hwS,eqt⟩

theorem front_open : IsOpenEmbedding q.front := by
  refine .of_continuous_injective_isOpenMap q.aff_continuous.restrict q.front_injective ?_
  intro U hU
  rw [open_iff,q.front_injective.preimage_image]
  exact ⟨hU,cross_open q.front_injective
    (fun u v e => (q.chart_overlap u v e).2.2) q.backward_chart hU⟩

theorem back_open : IsOpenEmbedding q.back := by
  refine .of_continuous_injective_isOpenMap q.inf_continuous.restrict q.back_injective ?_
  intro U hU
  rw [open_iff,q.back_injective.preimage_image]
  exact ⟨cross_open q.back_injective
    (fun u v e => (q.chart_overlap v u e.symm).2.1) q.forward_chart hU,hU⟩

#print axioms front_open
#print axioms back_open
end
end Bolza.Geo.Quintic
