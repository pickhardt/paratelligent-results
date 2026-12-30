import MSquare
import MLines

/-! # From one homotopy downstairs to a pair of lines upstairs
The two vertical edges move independently and may travel arbitrarily
far along their cuffs. No side path on the other side of either cuff
occurs in this statement. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
open scoped unitInterval

def down (a : Anchored D) (v : Sky) := C.proj a.origin v.val

theorem down_move (J : Frames a) (g : D.Γ) (v : Sky) :
    down a (move J g v) = down a v := J.over g v.val v.property

theorem down_line (a : Anchored D) (i : ℕ) (r : ℝ) :
    down a (line a i r) = C.path i r := a.coding.over i r

theorem move_mul (J : Frames a) (g h : D.Γ) (v : Sky) :
    move J (g*h) v = move J g (move J h v) := Subtype.ext (J.mul g h v.val)

theorem orbit (J : Frames a) {u v : Sky} (e : down a u = down a v) :
    ∃ f : D.Γ, move J f u = v := by
  obtain ⟨w,h⟩ := C.orbit a.origin _ _ u.property v.property e
  refine ⟨a.identify.symm w,Subtype.ext ?_⟩
  change (J.T _).L u.val = v.val
  rw [J.act,Equiv.apply_symm_apply,h]

theorem toHit (J : Frames a) {g : D.Γ} {i j : ℕ} {r s : ℝ}
    (h : move J g (line a j s) = line a i r) : onLift a i r g j s := by
  unfold onLift
  rw [← J.act]
  exact congrArg Subtype.val h

def blend (r s : ℝ) (z : I) := (1-z.val)*r + z.val*s

@[simp] theorem blend_zero (r s : ℝ) : blend r s 0 = r := by simp [blend]
@[simp] theorem blend_one (r s : ℝ) : blend r s 1 = s := by simp [blend]

variable [TopologicalSpace C.Point]

/-- A homotopy of paths on the surface. Only the reference arc has
a chosen lift. Its endpoints lie on the two specified template lines. -/
def Slides (J : Frames a) (i j k : ℕ) (u v : D.Γ) (r s : ℝ) : Prop :=
  ∃ (γ : C(I,Sky)) (lo hi : C(I,ℝ)) (H : C(I × I,C.Point)),
    γ 0 = move J u (line a j (lo 0)) ∧ γ 1 = move J v (line a k (hi 0)) ∧
    (∀ z, H (0,z) = down a (γ z)) ∧
    (∀ z, H (z,0) = C.path j (lo z)) ∧ (∀ z, H (z,1) = C.path k (hi z)) ∧
    (∀ z, H (1,z) = C.path i (blend r s z))

theorem Slides.align {J : Frames a} {i j k : ℕ} {u v : D.Γ} {r s : ℝ}
    (h : Slides J i j k u v r s) (cov : IsCoveringMap (down a)) :
    ∃ (f : D.Γ) (b d : ℝ),
      move J (f*u) (line a j b) = line a i r ∧
      move J (f*v) (line a k d) = line a i s := by
  obtain ⟨γ,lo,hi,H,L,R,h₀,left,right,h₁⟩ := h
  let A : C(I,Sky) := ⟨fun z => move J u (line a j (lo z)),
    (move_cont J u).comp ((line_cont J j).comp lo.continuous)⟩
  let B : C(I,Sky) := ⟨fun z => move J v (line a k (hi z)),
    (move_cont J v).comp ((line_cont J k).comp hi.continuous)⟩
  obtain ⟨top,t,α,β⟩ := RelativeLift.square cov H γ A B h₀
    (fun z => (left z).trans ((down_move J u _).trans (down_line a j (lo z))).symm)
    (fun z => (right z).trans ((down_move J v _).trans (down_line a k (hi z))).symm) L R
  obtain ⟨f,hf⟩ := orbit J (u := top 0) (v := line a i r)
    (by rw [t,h₁,blend_zero,down_line])
  have all : (fun z => move J f (top z)) = (fun z => line a i (blend r s z)) := by
    have hc : Continuous (blend r s) := by unfold blend; fun_prop
    apply cov.eq_of_comp_eq ((move_cont J f).comp top.continuous) ((line_cont J i).comp hc)
      _ (0:I) (by simpa only [Function.comp_apply,blend_zero] using hf)
    funext z
    exact (down_move J f (top z)).trans (((t z).trans (h₁ z)).trans (down_line a i _).symm)
  have last := congrFun all 1
  rw [blend_one,β] at last
  rw [α] at hf
  exact ⟨f,lo 1,hi 1,(move_mul J f u _).trans hf,(move_mul J f v _).trans last⟩

#print axioms Slides.align
end Joint
end
end Klein.Pants.Weave.Paving
