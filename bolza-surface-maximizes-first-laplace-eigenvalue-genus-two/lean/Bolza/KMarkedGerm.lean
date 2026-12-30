import KMarkedPatch
import KInverseGerm

/-! # Smooth forward changes of uniformizing disks

The source germ gives a smooth path in one of the two algebraic
patches of the marked curve. Inverting the appropriate coordinate of
the target disk lifts it, including at branch points and at infinity.
-/
namespace Bolza.Crossing.Forward
open Geo Geo.Quintic Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 21000

variable {Q : Geo.Quintic} {p : base.Curve → ℂ → base.Curve}
    {r : Q.Curve → ℂ → Q.Curve} {φ : base.Curve ≃ₜ Q.Curve}

theorem smooth_map (c : Tube.Centered p) (a : Forward base p)
    (d : Tube.Centered r) (k : Forward Q r) (h : SmoothMap Q φ) (x : base.Curve) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ContDiffAt ℝ 3 F 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), r (φ x) (F z) = φ (p x z) := by
  rcases marked_patch a h x with ⟨U,V,H,J,e,m⟩|⟨U,V,H,J,n,e,m⟩
  · have E := m.self_of_nhds
    rw [c.center] at E
    rw [E]
    obtain ⟨u,v,f,g,au,bv,q,t⟩ := affine d k (U 0) (V 0) e.self_of_nhds
    obtain ⟨G,o,w⟩ := d.op (Q.aff (U 0,V 0))
    have inj : InjOn (r (Q.aff (U 0,V 0))) G.source := w ▸ G.injOn
    obtain ⟨F,z,b,l⟩ := Parameter.smooth_lift (G.open_source.mem_nhds o) inj f g q t
      (Q.simple _) (Q.analytic_f _) H J au.symm bv.symm e
    refine ⟨F,z,b,?_⟩
    filter_upwards [l,m] with y ly my using ly.trans my.symm
  · have E := m.self_of_nhds
    simp only [c.center,Geo.Quintic.inf,n,if_true] at E
    rw [E]
    have n' := e.self_of_nhds
    simp [n,Geo.Quintic.rev] at n'
    obtain ⟨u,v,f,g,au,bv,q,t⟩ := north d k
    obtain ⟨G,o,w⟩ := d.op none
    have inj : InjOn (r none) G.source := w ▸ G.injOn
    have der : Q.rev (u 0) = 0 → deriv Q.rev (u 0) ≠ 0 := by
      intro _
      rw [au,Q.rev_deriv]
      exact one_ne_zero
    obtain ⟨F,z,b,l⟩ := Parameter.smooth_lift (G.open_source.mem_nhds o) inj f g q t
      der (Q.analytic_rev _) H J (n.trans au.symm) (n'.trans bv.symm) e
    refine ⟨F,z,b,?_⟩
    filter_upwards [l,m] with y ly my using ly.trans my.symm

#print axioms smooth_map
end
end Bolza.Crossing.Forward
