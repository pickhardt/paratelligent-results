import RModuli
import RFinal

/-! # A single spectral family realizing the intrinsic gap

Transfer a spectral basis to each chosen quintic representative. At the
central class use the given marked disk and trace so that all deformation
estimates use the same center. Equality of the intrinsic and variational
values holds at every class, independently of these choices.
-/
namespace Bolza.Geo
open Quasi Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 36000

private def MarkedDisk {q : Quintic} (b : UniformDisk q) : Prop :=
  ∃ (mark : q.Curve) (u : DiskBasis (area b.ν) b.cover),
    Mirrors.Oct.Presentation (b.cover mark) ∧ Thermal.DiskTrace b.ν b.cover u.lam

private theorem select_spectral (b : UniformDisk Quintic.base)
    (mb : MarkedDisk b) (ob : Crossing.OrdinaryProjection Quintic.base b.cover)
    (existence : SpectralExistence) (x : Moduli) :
    ∃ t : UniformDisk (chosen x), Crossing.OrdinaryProjection (chosen x) t.cover ∧
      Nonempty (DiskBasis (area t.ν) t.cover) ∧ (x = Quintic.base.moduli → MarkedDisk t) := by
  by_cases e : x = Quintic.base.moduli
  · subst x
    rw [chosen_base]
    obtain ⟨m,u,hm,h⟩ := mb
    exact ⟨b,ob,⟨u⟩,fun _ => ⟨m,u,hm,h⟩⟩
  obtain ⟨_,q,t,v,h,ot,_⟩ := existence x
  obtain ⟨r,w,hr,_⟩ := transfer_basis t v ot (h.trans (chosen_spec x).1.symm)
  exact ⟨r,hr,⟨w⟩,fun he => (e he).elim⟩

theorem spectral_family (b : UniformDisk Quintic.base) (mark : Quintic.base.Curve)
    (sides : Mirrors.Oct.Presentation (b.cover mark)) (u : DiskBasis (area b.ν) b.cover)
    (trace : Thermal.DiskTrace b.ν b.cover u.lam)
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover) (existence : SpectralExistence) :
    ∃ D : ChosenDisks, Nonempty (CentralBasis D) ∧ OrdinaryDisks D ∧ ScalarSpectra D ∧
      ∀ x : Moduli, gapOf (familyOn D) x = firstEigenvalue x := by
  choose D o v m using select_spectral b ⟨mark,u,sides,trace⟩ ob existence
  obtain ⟨r,w,s,h⟩ := m Quintic.base.moduli rfl
  refine ⟨D,⟨⟨r,s,w,h⟩⟩,fun x _ => o x,fun x _ _ => v x,?_⟩
  intro x
  obtain ⟨t⟩ := v x
  have k := (D x).first (o x) t
  rw [(chosen_spec x).1] at k
  exact ((D x).value t).symm.trans k.symm

#print axioms spectral_family
end
end Bolza.Geo
