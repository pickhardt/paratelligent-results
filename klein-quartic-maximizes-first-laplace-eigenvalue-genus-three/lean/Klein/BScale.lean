import BNode
import BEnergy

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

theorem scale (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : R*x ∈ Icc (0:ℝ) R :=
  ⟨mul_nonneg radius.1.le hx.1,mul_le_of_le_one_right radius.1.le hx.2⟩

namespace Phase
variable {k : ℝ} (p : Phase k)

theorem rescale (hk : 1 ≤ k) (h : p.f R = π) :
    Nonempty (Wave (k^2*R^2) (fun x => cosh (R*x))) := by
  obtain ⟨z,hz,z0,zp,q,r⟩ := p.node hk h
  have pr := radius.1
  have div : R*(z/R) = z := mul_div_cancel₀ _ pr.ne'
  have c : Continuous (fun x => R*x) := continuous_const.mul continuous_id'
  refine ⟨⟨fun x => p.y (R*x),fun x => R*p.flux (R*x),p.contY.comp c,
    continuous_const.mul (p.contFlux.comp c),?_,?_,?_,?_,z/R,?_,?_,?_,?_⟩⟩
  · intro t ht
    convert (p.yDeriv _ (scale t ht)).comp t ((hasDerivAt_id' t).const_mul R) using 1
    ring
  · intro t ht
    convert ((p.fluxDeriv _ (scale t ht)).comp t ((hasDerivAt_id' t).const_mul R)).const_mul R using 1
    ring
  · simp [(p.endpoints h).1]
  · simp [(p.endpoints h).2.1]
  · exact ⟨div_pos hz.1 pr,(div_lt_one pr).mpr hz.2⟩
  · simp only [div,z0]
  · simp only [div]
    exact mul_ne_zero pr.ne' zp
  · intro x hx ne
    have n : R*x ≠ z := fun e => ne (mul_left_cancel₀ pr.ne' (e.trans div.symm))
    rcases lt_or_gt_of_ne n with a|b
    · exact (q _ ⟨(scale x hx).1,a⟩).ne'
    · exact (r _ ⟨b,(scale x hx).2⟩).ne
#print axioms rescale
end Phase

end
end Klein.Sys.Shooting

