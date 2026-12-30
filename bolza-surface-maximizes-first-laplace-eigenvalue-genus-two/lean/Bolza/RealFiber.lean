import RealFamily
import RealQuintic

/-! Identifying a fiber with its compactified equation.

The same argument applies at every parameter, in particular at both
ends of the real segment. Restricting a product trivialization to a
single fiber gives a bijection onto the model. Its coordinate formulas
are continuous on each of the two equation loci. -/
namespace Bolza.Geo.RealFamily
open PC PC.Parameters TwoCharts Set
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {a : Parameters} (t : DiskProduct (actual a).cover.π)
    (q : Quintic) (z : ParamDisk) (h : q.f = a.poly z)

theorem model_t2 : T2Space t.F := by
  have hc : Continuous (fun y : t.F => t.trivialize.symm (segment 0,y)) :=
    t.trivialize.symm.continuous.comp (continuous_const.prodMk continuous_id)
  refine T2Space.of_injective_continuous ?_ hc
  intro x y e
  exact congrArg Prod.snd (t.trivialize.symm.injective e)

theorem model_compact : CompactSpace t.F := by
  let g (x : (actual a).T) := (t.trivialize x).2
  have hg : Continuous g := continuous_snd.comp t.trivialize.continuous
  have e : g '' (proj a ⁻¹' {segment 0}) = univ := by
    refine eq_univ_iff_forall.mpr fun y => ⟨t.trivialize.symm (segment 0,y),?_,?_⟩
    · change (actual a).cover.π (t.trivialize.symm (segment 0,y)) = segment 0
      rw [← t.over,t.trivialize.apply_symm_apply]
    · simp only [g,t.trivialize.apply_symm_apply]
  exact ⟨e ▸ (compact_fiber a (segment 0)).image hg⟩

def includePoint (a : Parameters) (q : Quintic) (z : ParamDisk) : q.Curve → Total a
  | none => .north z
  | some u => affine a (z,u.val)

theorem project_point (u : q.Curve) : proj a (includePoint a q z u) = z := by
  cases u with
  | none => rfl
  | some v => exact affine_proj a (z,v.val)

include h in
theorem include_injective : Function.Injective (includePoint a q z) := by
  have hm (u : {p : ℂ × ℂ // p.2^2 = q.f p.1}) : (z,u.val) ∈ points ParamDisk a.poly := by
    change u.val.2^2 = a.poly z u.val.1
    rw [← h]
    exact u.property
  intro u v e
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some w =>
      change Total.north z = affine a (z,w.val) at e
      rw [affine_at a _ (hm w)] at e
      contradiction
  | some w =>
    cases v with
    | none =>
      change affine a (z,w.val) = Total.north z at e
      rw [affine_at a _ (hm w)] at e
      contradiction
    | some y =>
      have eq := affine_inj a (hm w) (hm y) e
      exact congrArg some (Subtype.ext (congrArg Prod.snd eq))

include h in
theorem include_onto (u : Total a) (hu : proj a u = z) :
    ∃ p : q.Curve, includePoint a q z p = u := by
  cases u with
  | north b =>
    change b = z at hu
    subst b
    exact ⟨none,rfl⟩
  | finite w =>
    obtain ⟨⟨b,p⟩,hw⟩ := w
    change b = z at hu
    subst b
    have hp : p.2^2 = q.f p.1 := by rw [h]; exact hw
    exact ⟨some ⟨p,hp⟩,affine_at a _ hw⟩

def identify (h : q.f = a.poly z) : q.Curve ≃ t.F :=
  Equiv.ofBijective (fun u => (t.trivialize (includePoint a q z u)).2) (by
    constructor
    · intro u v e
      apply include_injective q z h
      apply t.trivialize.injective
      refine Prod.ext ?_ e
      rw [t.over,t.over]
      exact (project_point q z u).trans (project_point q z v).symm
    · intro w
      have over : proj a (t.trivialize.symm (z,w)) = z := by
        change (actual a).cover.π (t.trivialize.symm (z,w)) = z
        rw [← t.over,t.trivialize.apply_symm_apply]
      obtain ⟨u,e⟩ := include_onto q z h _ over
      refine ⟨u,?_⟩
      change (t.trivialize (includePoint a q z u)).2 = w
      rw [e,t.trivialize.apply_symm_apply])

theorem identify_aff (p : ℂ × ℂ) (hp : p.2^2 = q.f p.1) :
    identify t q z h (q.aff p) = (t.trivialize ((actual a).cover.affine (z,p))).2 := by
  rw [q.aff_eq p hp]
  rfl

theorem identify_inf (p : ℂ × ℂ) (hp : p.2^2 = q.rev p.1) :
    identify t q z h (q.inf p) = (t.trivialize ((actual a).cover.infinity (z,p))).2 := by
  change _ = (t.trivialize (infinity a (z,p))).2
  by_cases k : p.1 = 0
  · rw [Quintic.inf,if_pos k,infinity,if_pos k]
    rfl
  rw [Quintic.inf,if_neg k,from_second a (z,p) k]
  rw [q.rev_eq h] at hp
  have e : (p.2/p.1^3)^2 = q.f p.1⁻¹ := by
    rw [h]
    exact a.from_reciprocal _ _ _ k hp
  exact identify_aff t q z h _ e

def charts : q.Charts t.F where
  point := identify t q z h
  aff_cont := by
    have c : Continuous (fun p : ℂ × ℂ => (z,p)) := continuous_const.prodMk continuous_id
    have d : MapsTo (fun p => (z,p)) {p : ℂ × ℂ | p.2^2 = q.f p.1}
        (points ParamDisk a.poly) := by
      intro p hp
      change p.2^2 = a.poly z p.1
      rw [← h]
      exact hp
    exact ((continuous_snd.comp t.trivialize.continuous).comp_continuousOn
      ((actual a).cover.affine_cont.comp c.continuousOn d)).congr
        (fun p hp => identify_aff t q z h p hp)
  inf_cont := by
    have c : Continuous (fun p : ℂ × ℂ => (z,p)) := continuous_const.prodMk continuous_id
    have d : MapsTo (fun p => (z,p)) {p : ℂ × ℂ | p.2^2 = q.rev p.1}
        (points ParamDisk a.reciprocalFamily) := by
      intro p hp
      change p.2^2 = a.reciprocalFamily z p.1
      rw [← q.rev_eq h]
      exact hp
    exact ((continuous_snd.comp t.trivialize.continuous).comp_continuousOn
      ((actual a).cover.infinity_cont.comp c.continuousOn d)).congr
        (fun p hp => identify_inf t q z h p hp)

theorem charts_aff (p : ℂ × ℂ) (hp : p.2^2 = q.f p.1) :
    (charts t q z h).point (q.aff p) = (t.trivialize ((actual a).cover.affine (z,p))).2 :=
  identify_aff t q z h p hp

theorem charts_inf (p : ℂ × ℂ) (hp : p.2^2 = q.rev p.1) :
    (charts t q z h).point (q.inf p) = (t.trivialize ((actual a).cover.infinity (z,p))).2 :=
  identify_inf t q z h p hp

#print axioms model_t2
#print axioms model_compact
#print axioms identify
#print axioms charts
#print axioms charts_aff
#print axioms charts_inf
end
end Bolza.Geo.RealFamily
