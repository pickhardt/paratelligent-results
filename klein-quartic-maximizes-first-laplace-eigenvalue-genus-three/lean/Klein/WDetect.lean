import WSideTest
import WBulkTest
import WFaithful
import WIntegrate

/-! Each Hessian entry is determined by the scalar value.
For a jet of zero value the lower order terms and both boundary
terms vanish. The divergence formula then makes each Hessian
entry orthogonal to a dense space of test functions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology ENat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

private theorem on_graph (z : D) : z.val ∈ closure core := by
  rw [show closure core = (D : Set Raw) from closure_jets]
  exact z.property

private theorem probe_regular (u f : RealField) (hu : ∀ n, ContDiff ℝ 2 (u n))
    (hf : ∀ n, ContDiff ℝ 2 (f n)) (i j : Bool) (n : Face) (k : Bool) (z : ℂ) :
    ContDiffAt ℝ 1 (probe u f i j n k) z := by
  unfold probe
  split_ifs
  · exact (((hu n).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).mul
      (grad_smooth (hf n) i)).contDiffAt
  · exact contDiffAt_const

private theorem test_zero (a : Gauss) (z : D) (v : valL z.val = 0)
    (i j : Bool) (w : Raw) (hw : w ∈ core) : ⟪hes i j z.val,valL w⟫ = 0 := by
  obtain ⟨u,hu,t⟩ := hw
  obtain ⟨B,c,hb,eb⟩ := bulk_test u hu w t i j
  obtain ⟨S,hs,es⟩ := side_test u hu i j
  have r : B z.val = S z.val := by
    refine closure_minimal (s:=core) (t:={q : Raw | B q = S q}) ?_
      (isClosed_eq c S.continuous) (on_graph z)
    rintro q ⟨f,hf,k⟩
    have e := a (probe u f i j) (fun n b y _ => probe_regular u f hu hf i j n b y)
    exact (eb f hf q k).symm.trans (e.trans (es f hf q k))
  obtain ⟨f,b,l⟩ := a.laws.zero_traces z v
  exact (hb z.val f).symm.trans (r.trans (hs z.val (fun n => b n true) l))

private theorem detect_hessian (a : Gauss) (d : DenseRange includeL)
    (z : D) (v : valL z.val = 0) (i j : Bool) : hes i j z.val = 0 := by
  have e (x : Bulk) : ⟪hes i j z.val,x⟫ = 0 := by
    refine closure_minimal (s := Set.range includeL) (t := {y : Bulk | ⟪hes i j z.val,y⟫ = 0})
      ?_ (isClosed_eq (by fun_prop) continuous_const) (d x)
    rintro _ ⟨w,rfl⟩
    exact closure_minimal (s:=core) (t:={q : Raw | ⟪hes i j z.val,valL q⟫ = 0})
      (fun q h => test_zero a z v i j q h)
      (isClosed_eq (continuous_const.inner valL.continuous) continuous_const) (on_graph w)
  exact inner_self_eq_zero.mp (e _)

theorem Gauss.injective (a : Gauss) (d : DenseRange includeL) :
    Function.Injective includeL := by
  intro x y e
  apply sub_eq_zero.mp
  let z := x-y
  have v : valL z.val = 0 := show includeL (x-y) = 0 by rw [map_sub,e,sub_self]
  obtain ⟨f,b,t⟩ := a.laws.zero_traces z v
  have h := detect_hessian a d z v
  apply Subtype.ext
  exact Prod.ext v (Prod.ext (funext f) (Prod.ext (funext fun i => funext (h i))
    (Prod.ext (funext fun i => funext (b i)) (funext t))))

#print axioms Gauss.injective
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
