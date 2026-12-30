import MSlide

/-! # The quotient topology of the anchored plane

The Lorentz inner product of two different points of one fibre is
bounded away from one. Open rectangles at the diagonal therefore give
injectivity domains. A saturated open set is a union of deck translates. -/
namespace Klein.Pants.Weave.Paving.Joint
open Primitive Primitive.Lifted Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D}

def quotient (a : Anchored D) : TopologicalSpace C.Point :=
  TopologicalSpace.coinduced (down a) inferInstance

theorem neighborhoods_of_bound (a : Anchored D) {r : ℝ} (hr : 0 < r)
    (lo : ∀ i, r ≤ l i) :
    ∀ x, ∃ s : Set Sky, IsOpen s ∧ x ∈ s ∧ s.InjOn (down a) := by
  have one : 1 < cosh r := by
    rw [← Real.cosh_zero,cosh_lt_cosh,abs_zero,abs_of_pos hr]
    exact hr
  let f : Sky × Sky → ℝ := fun t => lor t.1.val t.2.val
  have cf : Continuous f := by unfold f lor Lifted.dot; fun_prop
  have op : IsOpen {z | f z < cosh r} := isOpen_lt cf continuous_const
  intro x
  have xx : f (x,x) < cosh r := x.property.1.trans_lt one
  obtain ⟨u,v,hu,hv,xu,xv,sub⟩ := isOpen_prod_iff.mp op x x xx
  refine ⟨u ∩ v,hu.inter hv,⟨xu,xv⟩,?_⟩
  intro y hy z hz e
  have close : lor y.val z.val < cosh r := sub (a := (y,z)) ⟨hy.1,hz.2⟩
  by_contra ne
  obtain ⟨i,n,h,le⟩ := C.toCover.motion y.property z.property e (mt Subtype.ext ne)
  have k := (lo i).trans (le_mul_of_one_le_left (C.positiveLength i).le
    (show (1:ℝ) ≤ n by exact_mod_cast h))
  have low : cosh r ≤ cosh (n*l i) := by
    rw [cosh_le_cosh,abs_of_pos hr,abs_of_pos (hr.trans_le k)]
    exact k
  exact (not_le.mpr close) (low.trans le)

theorem neighborhoods (a : Anchored D) (sys : ∀ i, 3.92932 < l i) :
    ∀ x, ∃ s : Set Sky, IsOpen s ∧ x ∈ s ∧ s.InjOn (down a) :=
  neighborhoods_of_bound a (r:=3.92932) (by norm_num) (fun i => (sys i).le)

/-- Properness of the primitive length list gives the same conclusion
even before the numerical systole estimate. -/
theorem neighborhoods_all (a : Anchored D) :
    ∀ x, ∃ s : Set Sky, IsOpen s ∧ x ∈ s ∧ s.InjOn (down a) := by
  obtain ⟨_,hr,lo⟩ := C.toFamily.shortest
  exact neighborhoods_of_bound a hr lo

theorem open_down (J : Frames a) :
    letI := quotient a
    IsOpenMap (down a) := by
  letI := quotient a
  intro s hs
  change IsOpen (down a ⁻¹' (down a '' s))
  have sat : down a ⁻¹' (down a '' s) = ⋃ g : D.Γ, move J g ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨g,hg⟩ := orbit J (u:=x) (v:=y) e.symm
      exact Set.mem_iUnion.mpr ⟨g,show move J g x ∈ s by rwa [hg]⟩
    · intro hx
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      exact ⟨move J g x,hg,down_move J g x⟩
  rw [sat]
  exact isOpen_iUnion (fun g => hs.preimage (move_cont J g))

#print axioms neighborhoods_all
#print axioms neighborhoods
#print axioms open_down
end
end Klein.Pants.Weave.Paving.Joint
