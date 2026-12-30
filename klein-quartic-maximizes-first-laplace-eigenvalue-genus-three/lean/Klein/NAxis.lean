import NHex
import NShape

/-! # Lifted cuffs as lines with a normal
Every lift of a closed geodesic has a unit normal for which its deck
translation is a standard roll. Two different lifts of the short curves
are separated by a definite distance, since a product of their
translations is again a deck motion and cannot be too short. -/
namespace Klein.Pants.Weave.Paving.Joint
open Mark Primitive Primitive.Lifted Real Hex
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}

theorem unit_sky (v : Sky) : lo v.val v.val = 1 := v.property.1
theorem up_sky (v : Sky) : 0 < v.val.1 := v.property.2

theorem cr_mix (c s : ℝ) (x y : Sp) : cr (c • x + s • y) (c • y + s • x) = (c^2-s^2) • cr x y := by
  ext <;> simp [cr] <;> ring

/-- The unit normal of one lifted line, compatible with its direction. -/
structure Axis (J : Frames a) (g : D.Γ) (i : ℕ) where
  N : Sp
  unit : lo N N = -1
  on : ∀ s, lo N (move J g (line a i s)).val = 0
  slide : ∀ s t, (move J g (line a i (s+t))).val = roll N t (move J g (line a i s)).val

theorem vol_det (p u v : Space) : Darts.Project.det3 p u v = vol p u v := by
  unfold Darts.Project.det3 det vol; ring

theorem axis (J : Frames a) (g : D.Γ) (i : ℕ) : Nonempty (Axis J g i) := by
  obtain ⟨x,w,tr,go⟩ := track J g i 0 (e := 1) (Or.inl rfl)
  have go' (u : ℝ) : (move J g (line a i u)).val = Hex.go x w u := by
    rw [go]; simp
  have xw := tr.tangent
  have c₁ : cr (cr x w) x = w := by
    have : cr (cr x w) x = lo x x • w - lo x w • x := by ext <;> simp [cr,lo] <;> ring
    rw [this,tr.point,xw]; module
  have c₂ : cr (cr x w) w = x := by
    have : cr (cr x w) w = lo x w • w - lo w w • x := by ext <;> simp [cr,lo] <;> ring
    rw [this,tr.speed,xw]; module
  have k₁ : lo x (cr x w) = 0 := cr_self _ _
  have k₂ : lo w (cr x w) = 0 := cr_right _ _
  have e (u : ℝ) : Hex.go x w u = cosh u • x + sinh u • w := by ext <;> simp [Hex.go]
  refine ⟨⟨cr x w,?_,?_,?_⟩⟩
  · have : lo (cr x w) (cr x w) = lo x x*lo w w-lo x w^2 := by unfold lo cr; ring
    rw [this,tr.point,tr.speed,xw]; ring
  · intro s
    rw [go',lo_go,lo_comm,k₁,lo_comm,k₂]; ring
  · intro s t
    rw [go',go',e,e]
    have lin (p q : ℝ) : cr (cr x w) (p • x + q • w) = p • w + q • x := by
      have : cr (cr x w) (p • x + q • w) = p • cr (cr x w) x + q • cr (cr x w) w := by
        ext <;> simp [cr] <;> ring
      rw [this,c₁,c₂]
    simp only [roll,lin,lo_add,lo_smul,k₁,k₂,cosh_add,sinh_add]
    module

namespace Axis
variable {J : Frames a} {g : D.Γ} {i : ℕ} (A : Axis J g i)

/-- A point of the plane on the normal's line lies on the lifted path. -/
theorem wall (v : Sky) : lo A.N v.val = 0 ↔ ∃ s, v = move J g (line a i s) := by
  refine ⟨fun h => ?_,fun ⟨s,h⟩ => h ▸ A.on s⟩
  let o := move J g (line a i 0)
  have oo := unit_sky o
  have no : lo A.N o.val = 0 := A.on 0
  have ex := Hex.expand A.unit oo no v.val
  have vn : lo v.val A.N = 0 := by rw [lo_comm]; exact h
  rw [vn] at ex
  have cc := cr_unit A.unit oo no
  have oc := cr_right A.N o.val
  have sq : lo v.val o.val^2-lo v.val (cr A.N o.val)^2 = 1 := by
    have := congrArg (lo v.val) ex
    simp only [lo_sub',lo_smul',vn] at this
    rw [unit_sky] at this
    linear_combination -this
  have pos := upper_pos (unit_sky v) oo (up_sky v) (up_sky o)
  let s := arsinh (-lo v.val (cr A.N o.val))
  have ss : sinh s = -lo v.val (cr A.N o.val) := sinh_arsinh _
  have cs : cosh s = lo v.val o.val := by
    have := cosh_sq s
    rw [ss] at this
    apply (sq_eq_sq₀ (cosh_pos s).le pos.le).mp
    linear_combination this-sq
  refine ⟨s,Subtype.ext ?_⟩
  have := A.slide 0 s
  rw [zero_add] at this
  rw [this,ex]
  change _ = roll A.N s o.val
  have on : lo o.val A.N = 0 := by rw [lo_comm]; exact no
  simp only [roll,on,ss,cs]; module

/-- The deck translation is the roll by the signed length. -/
theorem deck (n : ℤ) (v : Sp) :
    (J.T (g*D.axis i^n*g⁻¹)).L v = roll A.N (n*l i) v := by
  let T := J.T (g*D.axis i^n*g⁻¹)
  let o := move J g (line a i 0)
  let L : ℝ := n*l i
  have oo := unit_sky o
  have no : lo A.N o.val = 0 := A.on 0
  have inner (p q : Sp) : lo (T.L p) (T.L q) = lo p q := T.inner p q
  have at_ (s : ℝ) : T.L (move J g (line a i s)).val = roll A.N L (move J g (line a i s)).val := by
    have := congrArg Subtype.val (conj_shift J g i n s)
    exact this.trans (A.slide s L)
  have onO : T.L o.val = roll A.N L o.val := at_ 0
  have ex1 := A.slide 0 1
  have on : lo o.val A.N = 0 := by rw [lo_comm]; exact no
  have cN : T.L (cr A.N o.val) = roll A.N L (cr A.N o.val) := by
    have h := at_ (0+1)
    rw [ex1] at h
    have e : roll A.N 1 (move J g (line a i 0)).val = cosh 1 • o.val + sinh 1 • cr A.N o.val := by
      change roll A.N 1 o.val = _
      simp only [roll,on]; module
    have lin : roll A.N L (cosh 1 • o.val + sinh 1 • cr A.N o.val) =
        cosh 1 • roll A.N L o.val + sinh 1 • roll A.N L (cr A.N o.val) := by
      ext <;> simp [roll,cr,lo] <;> ring
    rw [e,lin,map_add,map_smul,map_smul,onO] at h
    have := add_left_cancel h
    exact smul_right_injective _ (sinh_pos_iff.mpr one_pos).ne' this
  have nn : T.L A.N = A.N := by
    -- the normal is the cross product of the two directions
    have key : ∀ z, lo (T.L A.N - A.N) (T.L z) = 0 := by
      intro z
      have back : A.N = cr o.val (cr A.N o.val) := by
        have : cr o.val (cr A.N o.val) = lo o.val o.val • A.N - lo A.N o.val • o.val := by
          ext <;> simp [cr,lo] <;> ring
        rw [this,oo,no]; module
      have two : cr (roll A.N L o.val) (roll A.N L (cr A.N o.val)) = A.N := by
        have cc : cr A.N (cr A.N o.val) = o.val := by rw [cr_cr,no,A.unit]; module
        have q₁ : roll A.N L o.val = cosh L • o.val + sinh L • cr A.N o.val := by
          simp only [roll,on]; module
        have q₂ : roll A.N L (cr A.N o.val) = cosh L • cr A.N o.val + sinh L • o.val := by
          have : lo (cr A.N o.val) A.N = 0 := by rw [lo_comm]; exact cr_self _ _
          simp only [roll,this,cc]; module
        have r := cr_mix (cosh L) (sinh L) o.val (cr A.N o.val)
        rw [q₁,q₂,r,cosh_sq_sub_sinh_sq,one_smul,←back]
      rw [lo_sub,inner]
      nth_rewrite 1 [back]
      rw [lo_cr,←vol_det]
      have v := T.volume o.val (cr A.N o.val) z
      rw [←v,vol_det,←lo_cr,onO,cN,two]; ring
    have all : ∀ y, lo (T.L A.N - A.N) y = 0 := by
      intro y
      obtain ⟨z,rfl⟩ := T.L.surjective y
      exact key z
    have q₁ := all (1,0,0)
    have q₂ := all (0,1,0)
    have q₃ := all (0,0,1)
    simp only [lo,mul_one,mul_zero,sub_zero,add_zero,zero_add,zero_sub,neg_eq_zero] at q₁ q₂ q₃
    exact sub_eq_zero.mp (Prod.ext q₁ (Prod.ext q₂ q₃))
  have ex := Hex.expand A.unit oo no v
  change T.L v = roll A.N L v
  have lin (p q r : ℝ) (x y z : Sp) : roll A.N L (p • x - q • y - r • z) =
      p • roll A.N L x - q • roll A.N L y - r • roll A.N L z := by
    ext <;> simp [roll,cr,lo] <;> ring
  have rN : roll A.N L A.N = A.N := by
    have : cr A.N A.N = 0 := by ext <;> simp [cr] <;> ring
    simp only [roll,this,A.unit]; module
  rw [ex,lin,map_sub,map_sub,map_smul,map_smul,map_smul,onO,cN,nn,rN]

#print axioms wall
#print axioms deck
end Axis
end
end Klein.Pants.Weave.Paving.Joint
