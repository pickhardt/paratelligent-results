import IGreenVelocity

/-! # Nonzero derivatives in the three regular parameters

At a branch point the polynomial is locally injective, so the ordinate
itself separates points. On the other affine fibers the abscissa
separates points near a given sheet. The same branch argument applies
at the origin of the reciprocal chart.
-/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 18000

theorem nonzero_of_inj {f : ℂ → ℂ} {S : Set ℂ} (a : AnalyticAt ℂ f 0)
    (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn f S) : deriv f 0 ≠ 0 := by
  obtain ⟨g,b,e,_,k⟩ := Parameter.inverse a h inj
  have q : f ∘ g =ᶠ[𝓝 (f 0)] id := k
  have d := q.deriv_eq
  have u : DifferentiableAt ℂ f (g (f 0)) := by rw [e]; exact a.differentiableAt
  rw [deriv_comp _ u b.differentiableAt,e,deriv_id] at d
  exact left_ne_zero_of_mul (d.trans_ne one_ne_zero)

variable {A : Type} {p : ℂ → A} {L : ℂ × ℂ → A}
    {u v F : ℂ → ℂ} {S : Set ℂ}

theorem local_injective {a : ℂ} (k : AnalyticAt ℂ F a) (d : deriv F a ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn F U := by
  have st : HasStrictDerivAt F (deriv F a) a := k.hasStrictFDerivAt.hasStrictDerivAt
  have j := st.hasStrictFDerivAt_equiv d
  let g := j.toPartialHomeomorph F
  exact ⟨g.source,g.open_source.mem_nhds j.mem_toPartialHomeomorph_source,g.injOn⟩

theorem branch_nonzero (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn p S)
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (e : ∀ᶠ w in 𝓝 (0:ℂ), v w ^ 2 = F (u w))
    (m : ∀ᶠ w in 𝓝 (0:ℂ), p w = L (u w,v w))
    (k : AnalyticAt ℂ F (u 0)) (d : deriv F (u 0) ≠ 0) : deriv v 0 ≠ 0 := by
  obtain ⟨U,s,j⟩ := local_injective k d
  let T := {w | w ∈ S ∧ u w ∈ U ∧ v w^2 = F (u w) ∧ p w = L (u w,v w)}
  have n : T ∈ 𝓝 (0:ℂ) := inter_mem h (inter_mem (hu.continuousAt s) (inter_mem e m))
  apply nonzero_of_inj hv n
  rintro x ⟨a,b,c,f⟩ y ⟨a',b',c',f'⟩ eq
  have i : u x = u y := j b b' (by rw [← c,← c',eq])
  apply inj a a'
  rw [f,f',i,eq]

theorem ordinary_nonzero (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn p S)
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (e : ∀ᶠ w in 𝓝 (0:ℂ), v w ^ 2 = F (u w))
    (m : ∀ᶠ w in 𝓝 (0:ℂ), p w = L (u w,v w))
    (n : v 0 ≠ 0) : deriv u 0 ≠ 0 := by
  have c : ContinuousAt (fun r : ℂ × ℂ => v r.1 + v r.2) (0,0) :=
    (hv.continuousAt.comp_of_eq continuousAt_fst rfl).add
      (hv.continuousAt.comp_of_eq continuousAt_snd rfl)
  have nn : v 0 + v 0 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero n
  obtain ⟨U,a,V,b,j⟩ := mem_nhds_prod_iff.mp (c.eventually_ne nn)
  let T := {w | w ∈ S ∧ w ∈ U ∧ w ∈ V ∧ v w^2 = F (u w) ∧ p w = L (u w,v w)}
  have k : T ∈ 𝓝 (0:ℂ) := inter_mem h (inter_mem a (inter_mem b (inter_mem e m)))
  apply nonzero_of_inj hu k
  rintro x ⟨i,f,_,g,q⟩ y ⟨i',_,f',g',q'⟩ eq
  have nz : v x + v y ≠ 0 := j (show (x,y) ∈ U ×ˢ V from ⟨f,f'⟩)
  have r : v x = v y := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (v x + v y) * (v x - v y) = 0 by rw [← sq_sub_sq,g,g',eq,sub_self])).resolve_left nz)
  apply inj i i'
  rw [q,q',eq,r]

#print axioms branch_nonzero
#print axioms ordinary_nonzero
end
end Bolza.Geo.SharedDisk
