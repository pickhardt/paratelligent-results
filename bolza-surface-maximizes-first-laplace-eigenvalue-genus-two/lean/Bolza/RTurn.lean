import RTuMetric
import HChosen
import IChartProjection
import IChartQuintic

/-! # Uniqueness of the disk metric on a fixed quintic

On each affine patch and at infinity the identity changes analytically
between the two centered covering coordinates. Apply the two-atlas
Schwarz lemma in both directions. No choice of continuous phase is needed.
-/
namespace Bolza.Geo
open Crossing Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {P : Quintic} (b t : UniformDisk P)
    (ob : OrdinaryProjection P b.cover) (ot : OrdinaryProjection P t.cover)
include ob ot

theorem UniformDisk.identity_lifts : TwoDisks.Lifts t.cover b.cover id := by
  have fb := ob.forward b.centered
  have ft := ot.forward t.centered
  rintro (_|⟨⟨z,w⟩,h⟩)
  · obtain ⟨u,v,f,g,k,l,e,m⟩ := fb.north b.centered
    obtain ⟨U,V,F,G,K,L,E,M⟩ := ft.north t.centered
    obtain ⟨B,o,d⟩ := b.centered.op none
    have j : InjOn (b.cover none) B.source := d ▸ B.injOn
    obtain ⟨Z,A,a,r⟩ := Parameter.change (B.open_source.mem_nhds o) j f g e m
      (P.analytic_rev _) (by rw [k,P.rev_deriv];exact fun _ => one_ne_zero)
      F G E (K.trans k.symm) (L.trans l.symm)
    refine ⟨Z,A,a,?_⟩
    filter_upwards [M,r] with s hs rs using hs.trans rs.symm
  · rw [← P.aff_eq (z,w) h]
    obtain ⟨u,v,f,g,k,l,e,m⟩ := fb.affine b.centered z w h
    obtain ⟨U,V,F,G,K,L,E,M⟩ := ft.affine t.centered z w h
    obtain ⟨B,o,d⟩ := b.centered.op (P.aff (z,w))
    have j : InjOn (b.cover (P.aff (z,w))) B.source := d ▸ B.injOn
    obtain ⟨Z,A,a,r⟩ := Parameter.change (B.open_source.mem_nhds o) j f g e m
      (P.analytic_f _) (P.simple _) F G E (K.trans k.symm) (L.trans l.symm)
    refine ⟨Z,A,a,?_⟩
    filter_upwards [M,r] with s hs rs using hs.trans rs.symm

theorem uniform_turn : ∃ a : P.Curve → ℂ, (∀ x, ‖a x‖ = 1) ∧
    ∀ x z, z ∈ Tube.unitDisk → t.cover x z = b.cover x (a x*z) := by
  choose a h e using TwoDisks.global t.centered b.centered
    (b.identity_lifts t ob ot) (t.identity_lifts b ot ob) (fun _ => rfl)
  exact ⟨a,h,e⟩

#print axioms uniform_turn
end
end Bolza.Geo
