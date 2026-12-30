import VSplit

/-! The exact level ideal of the principal matrices. All four coefficients
run through Z[η] independently. At the distinguished real place this
description depends only on the matrix, even though a coordinate in
Hurwitz may have many different extensions away from the three roots. -/
namespace Klein.Stability.Tiles.Triangulation.KSV
open Hurwitz
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000

def integers : Set ℝ := {r | ∃ a b c : ℤ, r = a + b*eta + c*eta^2}

theorem evaluate (f : ℝ → ℝ) (h : IntegralCubic f) : f eta ∈ integers := by
  obtain ⟨a,b,c,e⟩ := h
  exact ⟨a,b,c,e _ eta_spec.1⟩

theorem represent {x : ℝ} (h : x ∈ integers) :
    ∃ f : ℝ → ℝ, IntegralCubic f ∧ f eta = x := by
  obtain ⟨a,b,c,rfl⟩ := h
  exact ⟨fun z => a+b*z+c*z^2,⟨a,b,c,fun _ _ => rfl⟩,rfl⟩

def order : Set SplitMatrix := {m |
  ∃ a ∈ integers, ∃ b ∈ integers, ∃ c ∈ integers, ∃ d ∈ integers,
    m = realSplit (a,b,c,d)}

theorem integral (q : Hurwitz) : realMatrix q ∈ order :=
  ⟨_,evaluate _ q.ia,_,evaluate _ q.ib,_,evaluate _ q.ic,_,evaluate _ q.id,rfl⟩

theorem listed {m : SplitMatrix} (h : m ∈ order) : ∃ q : Hurwitz, realMatrix q = m := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := h
  obtain ⟨f,i,rfl⟩ := represent ha
  obtain ⟨g,j,rfl⟩ := represent hb
  obtain ⟨r,k,rfl⟩ := represent hc
  obtain ⟨s,l,rfl⟩ := represent hd
  exact ⟨⟨f,g,r,s,i,j,k,l⟩,rfl⟩

def level : Set SplitMatrix :=
  {m | m.det = 1 ∧ ∃ r ∈ order, m = 1 + (2-eta) • r}

theorem principal_eq (q : Hurwitz) :
    realMatrix q.principal = 1 + (2-eta) • realMatrix q.neg := by
  unfold realMatrix
  rw [←realSplit_one,←map_smul,←map_add]
  apply congrArg realSplit
  ext <;> simp [principal,neg] <;> ring

theorem mem (q : Hurwitz) (n : q.principal.nrd eta = 1) : realMatrix q.principal ∈ level :=
  ⟨(realMatrix_det _).trans n,_,integral _,principal_eq q⟩

theorem exact_level (m : SplitMatrix) : m ∈ level ↔
    ∃ q : Hurwitz, q.principal.nrd eta = 1 ∧ realMatrix q.principal = m := by
  constructor
  · rintro ⟨d,u,h,e⟩
    obtain ⟨q,rfl⟩ := listed h
    have dn : realMatrix q.neg.neg = realMatrix q := by simp [realMatrix,neg]
    have s : realMatrix q.neg.principal = m := by rw [principal_eq,dn,e]
    exact ⟨q.neg,by rw [←realMatrix_det,s,d],s⟩
  · rintro ⟨q,n,rfl⟩
    exact mem q n

#print axioms integral
#print axioms exact_level
end
end Klein.Stability.Tiles.Triangulation.KSV
