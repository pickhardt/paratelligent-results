import VIdentifyArea

/-! # The arithmetic disk quotient

The open map from the disk to the quartic has exactly the principal
congruence orbits as fibers. Its quotient topology therefore agrees with
the topology of the quartic, including at the images of chamber vertices. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open Hurwitz _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

abbrev UnitDisk := {z : ℂ // ‖z‖ < 1}

def orbits : Setoid UnitDisk where
  r x y := Related gamma x.val y.val
  iseqv := by
    constructor
    · exact fun x => orbit_refl x.val
    · exact fun {x _} => orbit_symm x.property
    · exact fun {x _ _} => orbit_trans x.property

variable (u : EdgeModel)

def diskMap (z : UnitDisk) : KleinCurve := u.disk.mapDisk z.val

theorem disk_cont : Continuous (diskMap u) :=
  u.disk.map_cont.comp_continuous continuous_subtype_val
    (fun z => by simpa [mem_ball] using z.property)

theorem disk_open : IsOpenMap (diskMap u) := by
  intro V o
  have d : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have s : Subtype.val '' V ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨z,_,rfl⟩
    simpa [mem_ball] using z.property
  have h := u.disk.open_image _ (d.isOpenMap_subtype_val V o) s
  rw [Set.image_image] at h
  exact h

theorem disk_onto : Function.Surjective (diskMap u) := by
  intro p
  obtain ⟨x,rfl⟩ := onto u p
  exact ⟨⟨position x,pos_in x⟩,rfl⟩

theorem disk_ker : orbits = Setoid.ker (diskMap u) := by
  apply Setoid.ext
  intro p q
  exact (fibers u p.property q.property).symm

theorem disk_quotient (u : EdgeModel) :
    ∃ H : Quotient orbits ≃ₜ KleinCurve,
      ∀ z : UnitDisk, H (Quotient.mk orbits z) = u.disk.mapDisk z.val := by
  have qm := (disk_open u).isQuotientMap (disk_cont u) (disk_onto u)
  have t : ∀ r : Setoid UnitDisk, r = Setoid.ker (diskMap u) →
      ∃ H : Quotient r ≃ₜ KleinCurve, ∀ z, H (Quotient.mk r z) = diskMap u z := by
    rintro _ rfl
    exact ⟨Topology.IsQuotientMap.homeomorph (f:=⟨diskMap u,disk_cont u⟩) qm,fun _ => rfl⟩
  exact t orbits (disk_ker u)

/-- Each labelled chamber maps into the orbit quotient by its placed
disk coordinate. Passing to the three seam identifications gives a
homeomorphism. -/
theorem seam_orbits (u : EdgeModel) :
    ∃ H : Quotient seams ≃ₜ Quotient orbits,
      ∀ x : Faces, H (Quotient.mk seams x) = Quotient.mk orbits ⟨position x,pos_in x⟩ := by
  obtain ⟨P,p⟩ := identify u
  obtain ⟨Q,q⟩ := disk_quotient u
  refine ⟨P.trans Q.symm,?_⟩
  intro x
  apply Q.injective
  rw [Homeomorph.trans_apply,Homeomorph.apply_symm_apply,p,q]
  rfl

#print axioms disk_quotient
#print axioms seam_orbits
end
end Klein.Stability.Tiles.Triangulation.Standard
