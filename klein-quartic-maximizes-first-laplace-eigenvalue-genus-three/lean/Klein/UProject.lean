import UMat

/-! The reduced matrix determines an existing chamber label uniquely.
Multiplication of the reductions computes the product on labels. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Projective ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

theorem project_scale (m : Mat) (h : m.good) :
    m = Mat.scaled m.pivot m.fixed := by
  rw [Mat.fixed,Mat.scaled_scaled,mul_comm m.pivot,inverse _ (Mat.pivot_nz h),Mat.scaled_one]

theorem project_name (m : Mat) (h : m.good) :
    ∃ i : Symmetry.G, ∃ t : ZMod 7, t ≠ 0 ∧ m = Mat.scaled t (rep i) := by
  have d := Atlas.decode _ (admissible (Mat.fixed_good h) (Mat.normalized h))
  let i : Symmetry.G := ⟨_,d.1⟩
  have e : rep i = m.fixed := by
    rw [rep,enumeration]
    exact (congrArg mat d.2).trans (raw_mat _)
  exact ⟨i,m.pivot,Mat.pivot_nz h,by rw [e];exact project_scale _ h⟩

theorem project_unique {x : Mat} {i j : Symmetry.G}
    (u : ∃ t : ZMod 7, t ≠ 0 ∧ x = Mat.scaled t (rep i))
    (v : ∃ t : ZMod 7, t ≠ 0 ∧ x = Mat.scaled t (rep j)) : i = j := by
  obtain ⟨s,hs,e⟩ := u
  obtain ⟨t,ht,f⟩ := v
  exact rep_inj (Mat.scaled_eq (canonical i) (canonical j) hs ht (e.symm.trans f))

theorem project_sign {m : Mat} {i : Symmetry.G} {s : ZMod 7}
    (n : s ≠ 0) (e : m = Mat.scaled s (rep i)) (b : Bool)
    (d : m.det = if b then 1 else -1) : (item i).sign = b := by
  have k : ∀ (c r : ZMod 7) (p : Bool), c ≠ 0 → c^2*r = (if p then 1 else -1) →
      [1,2,4].contains r.val = p := by decide +kernel
  obtain ⟨_,hb,hc,_,_⟩ := listed _ (named i)
  rw [e,Mat.det_scaled] at d
  rw [Column.G.sign,← determinant _ hb hc]
  exact k s _ b n d

theorem project_mul {x y : Mat} {i j k : Symmetry.G}
    (u : ∃ t : ZMod 7, t ≠ 0 ∧ x = Mat.scaled t (rep i))
    (v : ∃ t : ZMod 7, t ≠ 0 ∧ y = Mat.scaled t (rep j))
    (e : (item i).times (item j) = item k) :
    ∃ t : ZMod 7, t ≠ 0 ∧ x.mul y = Mat.scaled t (rep k) := by
  obtain ⟨s,hs,rfl⟩ := u
  obtain ⟨t,ht,rfl⟩ := v
  let m := (rep i).mul (rep j)
  have h : m.good := Mat.mul_good (good i) (good j)
  have q : rep k = m.fixed := by
    rw [rep,← e,link,raw_mat]
    rfl
  refine ⟨s*(t*m.pivot),nz_mul _ _ hs (nz_mul _ _ ht (Mat.pivot_nz h)),?_⟩
  rw [Mat.scaled_mul,Mat.mul_scaled,q,← Mat.scaled_scaled,← Mat.scaled_scaled,
    ← project_scale m h]

#print axioms project_name
#print axioms project_mul
#print axioms project_sign
end
end Klein.Stability.Tiles.Triangulation

