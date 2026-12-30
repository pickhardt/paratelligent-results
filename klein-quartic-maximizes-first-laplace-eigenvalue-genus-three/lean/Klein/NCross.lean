import NSides
import ARecenter

/-! # A crossing curve passes from one side of the cuff to the other
The side is read from the determinant of the two directions. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex Pf Pf.Homology Short
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D} {J : Frames a}

theorem normal_eq {N o w : Sp} (oo : lo o o = 1) (no : lo N o = 0) (h : cr N o = w) :
    N = cr o w := by
  have e : cr o (cr N o) = lo o o • N - lo N o • o := by
    ext <;> simp [cr,lo] <;> ring
  rw [←h,e,oo,no]; module

theorem crossing_side {i j : ℕ} {r s : ℝ} (hit : C.path i r = C.path j s) (A : Axis J 1 j) :
    ∃ f : D.Γ, ∀ u, lo A.N (move J f (line a i (r+u))).val =
      -(sinh u*det (C.tangent i r) (C.tangent j s)) := by
  let x := C.path j s
  let M : Space → Space := fun p => (J.T (a.coding.sheet j s)).L ((J.F x).L p)
  have onJ (u : ℝ) : (line a j (s+u)).val = M (ray u (C.tangent j s)) := by
    have h := J.move j s (s+u)
    rw [add_sub_cancel_left] at h
    exact h.symm
  have onI (u : ℝ) : (move J (a.coding.sheet j s*(a.coding.sheet i r)⁻¹) (line a i (r+u))).val =
      M (ray u (C.tangent i r)) := by
    have h := J.move i r (r+u)
    rw [add_sub_cancel_left,hit] at h
    change (J.T _).L (a.coding.lifted i (r+u)) = _
    rw [←h,←J.mul,inv_mul_cancel_right]
  have lin (u : ℝ) (τ : V) : M (ray u τ) = cosh u • M base + sinh u • M (0,τ) := by
    have e : ray u τ = cosh u • base + sinh u • ((0,τ) : Space) := by
      ext <;> simp [ray,base]
    rw [e]; simp only [M,map_add,map_smul]
  let o := M base
  let w := M (0,C.tangent j s)
  have o_eq : (line a j s).val = o := by
    have := onJ 0
    rw [add_zero,lin] at this
    rw [this]; simp [o]
  have mv (t : ℝ) : (move J 1 (line a j t)).val = (line a j t).val := J.one _
  have oo : lo o o = 1 := by rw [←o_eq]; exact unit_sky _
  have no : lo A.N o = 0 := by rw [←o_eq,←mv]; exact A.on s
  have on : lo o A.N = 0 := by rw [lo_comm]; exact no
  have hw : cr A.N o = w := by
    have h := A.slide s 1
    rw [mv,mv,o_eq,onJ,lin] at h
    simp only [roll,on] at h
    have s1 : sinh (1:ℝ) ≠ 0 := (sinh_pos_iff.mpr one_pos).ne'
    have h' : sinh (1:ℝ) • cr A.N o = sinh (1:ℝ) • w := by
      have h₂ : cosh (1:ℝ) • o + sinh (1:ℝ) • w = cosh (1:ℝ) • o + sinh (1:ℝ) • cr A.N o := by
        rw [show cosh (1:ℝ) • o + sinh (1:ℝ) • w = _ from h]; module
      exact (add_left_cancel h₂).symm
    exact smul_right_injective _ s1 h'
  have nn := normal_eq oo no hw
  refine ⟨a.coding.sheet j s*(a.coding.sheet i r)⁻¹,fun u => ?_⟩
  rw [onI,lin,lo_add',lo_smul',lo_smul',no,nn,lo_cr,←vol_det]
  have v : Darts.Project.det3 o w (M (0,C.tangent i r)) =
      Darts.Project.det3 base (0,C.tangent j s) (0,C.tangent i r) := by
    change Darts.Project.det3 ((J.T _).L _) ((J.T _).L _) ((J.T _).L _) = _
    rw [(J.T _).volume,(J.F _).volume]
  rw [v]
  simp only [Darts.Project.det3,base,det]; ring

#print axioms crossing_side
end
end Klein.Pants.Weave.Paving.Joint
