import WPoint
import WPair
import WCoreSmooth

/-! Testing a single Hessian component against a smooth scalar.
In the orthonormal frame the connection contributes the other
gradient component, with sign determined by the two indices. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 37000

private theorem component_div {f u : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    {z : ℂ} (hz : ‖z‖ < 1) (i j : Bool) :
    divAt (fun k y => if k = j then u y * rgradient f y i else 0) z =
    rhessianAt f z i j * u z +
      rgradient f z i * (rgradient u z j + Radial.coord j z * u z) +
      rgradient f z (!i) * ((if i = j then (-1:ℝ) else 1) * Radial.coord (!j) z * u z) := by
  have g := grad_mul (hu.differentiable (by norm_num) z)
    ((grad_smooth hf i).differentiable le_rfl z) j
  have n (k : Bool) : rgradient (fun _ => 0) z k = 0 := by simp [rgradient,rpartialLine]
  rw [hess_expand hf hz] at g
  cases j <;> simp only [divAt,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,n,g]
  all_goals cases i <;> simp [Radial.coord] <;> ring

private theorem testing_coefficient (a : Faces → ℝ) (c : Continuous a) :
    ∃ A : Bulk, ∀ᵐ x ∂μ, A x = a x := by
  have h : MemLp a 2 μ := c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨h.toLp a,h.coeFn_toLp⟩

private theorem coord_continuous (j : Bool) :
    Continuous (fun x : Faces => Radial.coord j x.2.val) := by
  cases j <;> simp [Radial.coord] <;> fun_prop

theorem bulk_test (u : RealField) (hu : ∀ n, ContDiff ℝ 2 (u n)) (z : Raw) (e : HasJet u z)
    (i j : Bool) :
    ∃ L : Raw → ℝ, Continuous L ∧
      (∀ w, (∀ k, grad k w = 0) → L w = ⟪hes i j w,valL z⟫) ∧
      ∀ (f : RealField) (_ : ∀ n, ContDiff ℝ 2 (f n)) (w : Raw), HasJet f w →
        (∫ x : Faces, divAt (fun k y => if k = j then u x.1 y * rgradient (f x.1) y i
          else 0) x.2.val ∂μ) = L w := by
  have c := field_cont u hu
  obtain ⟨A,ha⟩ := testing_coefficient _
    ((first_cont u hu j).add ((coord_continuous j).mul c))
  obtain ⟨B,hb⟩ := testing_coefficient _
    (((continuous_const (y:=if i = j then (-1:ℝ) else 1)).mul (coord_continuous (!j))).mul c)
  refine ⟨fun w => ⟪hes i j w,valL z⟫ + ⟪grad i w,A⟫ + ⟪grad (!i) w,B⟫,?_,?_,?_⟩
  · exact (((hes i j).continuous.inner continuous_const).add
      ((grad i).continuous.inner continuous_const)).add
        ((grad (!i)).continuous.inner continuous_const)
  · intro w h
    simp [h]
  · intro f hf w hw
    have q := plus (plus (pair (hes i j w) (valL z)) (pair (grad i w) A)) (pair (grad (!i) w) B)
    refine (integral_congr_ae ?_).trans q.2
    filter_upwards [ha,hb,e.value,hw.second i j,hw.first i,hw.first (!i)]
      with x xa xb xv xd xi xn
    change _ = w.2.2.1 i j x * z.1 x + w.2.1 i x * A x + w.2.1 (!i) x * B x
    rw [xa,xb,xv,xd,xi,xn]
    exact component_div (hf x.1) (hu x.1) x.2.property.1 i j

#print axioms bulk_test
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
