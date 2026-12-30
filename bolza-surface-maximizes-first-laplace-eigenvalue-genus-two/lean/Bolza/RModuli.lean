import RInvariant

/-! # An intrinsic first eigenvalue on branch moduli

The set of possible values is a singleton as soon as there is one
spectral realization. This definition does not choose an atlas, phase,
probability area, marking or eigenbasis on moduli space. -/
namespace Bolza.Geo
open Quasi Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 33000

def RealizesGap (x : Moduli) (r : ℝ) : Prop :=
  ∃ (q : Quintic) (t : UniformDisk q) (v : DiskBasis (area t.ν) t.cover),
    q.moduli = x ∧ Crossing.OrdinaryProjection q t.cover ∧ v.lam 0 = r

def firstEigenvalue (x : Moduli) : ℝ := sInf {r | RealizesGap x r}

def SpectralExistence : Prop := ∀ x : Moduli, ∃ r, RealizesGap x r

theorem RealizesGap.unique {x : Moduli} {r s : ℝ} (h : RealizesGap x r)
    (k : RealizesGap x s) : r = s := by
  obtain ⟨p,b,u,e,ob,rfl⟩ := h
  obtain ⟨q,t,v,g,ot,rfl⟩ := k
  exact same_eigenvalue t b v u ot ob (e.trans g.symm)

theorem RealizesGap.value {x : Moduli} {r : ℝ} (h : RealizesGap x r) :
    firstEigenvalue x = r := by
  have e : {s | RealizesGap x s} = {r} := by
    ext s
    exact ⟨fun k => RealizesGap.unique k h,fun k => (Set.mem_singleton_iff.mp k).symm ▸ h⟩
  rw [firstEigenvalue,e,csInf_singleton]

theorem UniformDisk.first {q : Quintic} (t : UniformDisk q)
    (ot : Crossing.OrdinaryProjection q t.cover) (v : DiskBasis (area t.ν) t.cover) :
    firstEigenvalue q.moduli = v.lam 0 :=
  (show RealizesGap q.moduli (v.lam 0) from ⟨q,t,v,rfl,ot,rfl⟩).value

#print axioms RealizesGap.value
#print axioms UniformDisk.first
end
end Bolza.Geo
