import WEstimate

/-! # Uniqueness of a broken jet with prescribed values

The positive boundary weight detects the two value traces separately.
Green's identity then gives the first derivatives and the second flux
identity detects the traces of those derivatives. Density of the domain
in the bulk space identifies the Laplacian. Bochner's identity applies
at this stage since both pairs of traces now match. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

theorem edge_coercive (f : EdgeL) : (1/100 : ℝ) * ‖f‖^2 ≤ ⟪f,Dmul f⟫ := by
  rw [← (weighted_edge f).2,← (normL2 f).2,← integral_const_mul]
  apply integral_mono_ae ((normL2 f).1.const_mul _) (weighted_edge f).1
  exact Filter.Eventually.of_forall fun p => mul_le_mul_of_nonneg_right
    ((pole.inside p).trans (Real.self_le_sinh_iff.mpr (by linarith only [pole.inside p])))
    (sq_nonneg _)

private theorem pair_zero {E : Type} [NormedAddCommGroup E] {x y : E}
    (e : ‖x‖^2 + ‖y‖^2 ≤ 0) : x = 0 ∧ y = 0 := by
  constructor <;> apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [e,sq_nonneg ‖x‖,sq_nonneg ‖y‖]

private theorem edge_zero {x y : EdgeL} (e : edgeForm x y ≤ 0) : x = 0 ∧ y = 0 := by
  apply pair_zero
  unfold edgeForm at e
  linarith only [e,edge_coercive x,edge_coercive y]

private theorem edge_nonneg (x y : EdgeL) : 0 ≤ edgeForm x y := by
  unfold edgeForm
  linarith only [edge_coercive x,edge_coercive y,sq_nonneg ‖x‖,sq_nonneg ‖y‖]

theorem Laws.zero_traces (a : Laws) (z : D) (v : valL z.val = 0) :
    (∀ i, grad i z.val = 0) ∧ (∀ b i, bank b i z.val = 0) ∧ (∀ b, tanL b z.val = 0) := by
  have f := a.field z
  simp only [FieldFlux,v,map_zero,inner_zero_right,add_zero,mul_zero] at f
  obtain ⟨l,r⟩ := edge_zero f.le
  have p := a.parts z z
  simp only [Green,v,l,r,inner_zero_right,add_zero,sub_zero,real_inner_self_eq_norm_sq] at p
  obtain ⟨x,y⟩ := pair_zero p.le
  have g := a.gradient z
  simp only [GradFlux,x,y,map_zero,inner_zero_right,add_zero,mul_zero] at g
  obtain ⟨u,w⟩ := edge_zero (show edgeForm (bank false true z.val) (bank true true z.val) ≤ 0 by
    linarith only [g,edge_nonneg (tanL false z.val) (tanL true z.val)])
  obtain ⟨t,s⟩ := edge_zero (show edgeForm (tanL false z.val) (tanL true z.val) ≤ 0 by
    linarith only [g,edge_nonneg (bank false true z.val) (bank true true z.val)])
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i <;> assumption
  · intro b i
    cases b <;> cases i <;> assumption
  · intro b
    cases b <;> assumption

private theorem lap_zero (a : Laws) (d : DenseRange includeL) (z : D)
    (f : ∀ i, grad i z.val = 0) (b : ∀ i j, bank i j z.val = 0) : delta z.val = 0 := by
  have e : ∀ v : Bulk, ⟪delta z.val,v⟫ = 0 := by
    intro v
    refine closure_minimal (s := Set.range includeL) (t := {x : Bulk | ⟪delta z.val,x⟫ = 0})
      ?_ (isClosed_eq (by fun_prop) continuous_const) (d v)
    rintro _ ⟨w,rfl⟩
    have p := a.parts z w
    simp only [Green,f,b,inner_zero_left,add_zero,sub_zero] at p
    exact p.symm
  exact inner_self_eq_zero.mp (e _)

private theorem hess_zero (h : Bochner) (z : D) (f : ∀ i, grad i z.val = 0)
    (b : ∀ i j, bank i j z.val = 0) (d : delta z.val = 0) :
    ∀ i j, hes i j z.val = 0 := by
  have m : Matches z.val := fun i => (b false i).trans (b true i).symm
  have p := h z m
  simp only [H2,G2,d,f,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at p
  have q := pair_zero (show ‖hes false false z.val‖^2 + ‖hes false true z.val‖^2 ≤ 0 by
    linarith only [p,sq_nonneg ‖hes true false z.val‖,sq_nonneg ‖hes true true z.val‖])
  have r := pair_zero (show ‖hes true false z.val‖^2 + ‖hes true true z.val‖^2 ≤ 0 by
    linarith only [p,sq_nonneg ‖hes false false z.val‖,sq_nonneg ‖hes false true z.val‖])
  intro i j
  cases i <;> cases j
  · exact q.1
  · exact q.2
  · exact r.1
  · exact r.2

theorem faithful_of_dense (d : DenseRange includeL) (a : Laws) (h : Bochner) :
    Function.Injective includeL := by
  intro x y e
  apply sub_eq_zero.mp
  let z := x-y
  have v : valL z.val = 0 := show includeL (x-y) = 0 by rw [map_sub,e,sub_self]
  obtain ⟨f,b,t⟩ := a.zero_traces z v
  have u := hess_zero h z f b (lap_zero a d z f b)
  apply Subtype.ext
  exact Prod.ext v (Prod.ext (funext f) (Prod.ext (funext fun i => funext (u i))
    (Prod.ext (funext fun i => funext (b i)) (funext t))))

theorem Eigenbasis.dense_domain {g : ℝ} (b : Eigenbasis g) : DenseRange includeL := by
  have t : Set.range (includeL ∘ b.mode) ⊆ Set.range includeL := by
    rintro _ ⟨n,rfl⟩
    exact ⟨b.mode n,rfl⟩
  have m : Submodule.span ℝ (Set.range (includeL ∘ b.mode)) ≤ LinearMap.range includeL :=
    Submodule.span_le.mpr t
  intro x
  exact Submodule.topologicalClosure_mono m (b.dense (show x ∈ (⊤ : Submodule ℝ Bulk) from
    Submodule.mem_top))

theorem Eigenbasis.faithful {g : ℝ} (b : Eigenbasis g) (a : Laws) (h : Bochner) :
    Function.Injective includeL := faithful_of_dense b.dense_domain a h

#print axioms edge_coercive
#print axioms Laws.zero_traces
#print axioms faithful_of_dense
#print axioms Eigenbasis.faithful
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
