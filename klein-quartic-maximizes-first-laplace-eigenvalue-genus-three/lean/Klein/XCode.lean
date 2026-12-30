import WEdgeBasis

/-! # Coding the two banks of the vector trace
The scalar and vector spaces below are real separable Hilbert spaces.
Injecting scalar edge functions proves that the two vector spaces are
infinite dimensional. We use countable Hilbert bases to identify them. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 175000
set_option maxRecDepth 38000

abbrev K := PiLp 2 (fun _ : Bool => Lp ℂ 2 ν)
abbrev Bundle := PiLp 2 (fun _ : Bool => PiLp 2 (fun _ : Fin 8 => K))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]

private theorem countable_index {w : Set E} (b : HilbertBasis w ℝ E)
    (e : ⇑b = ((↑) : w → E)) : Countable w := by
  haveI : DiscreteTopology w := by
    apply DiscreteTopology.of_forall_le_dist (r:=1) zero_lt_one
    intro i j h
    change 1 ≤ dist (i.val) (j.val)
    rw [← congrFun e i,← congrFun e j,dist_eq_norm]
    have eq := norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,b.orthonormal.inner_eq_zero h] at eq
    nlinarith only [eq,norm_nonneg (b i - b j)]
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private def basis [CompleteSpace E] (f : EdgeL →ₗ[ℝ] E) (hf : Function.Injective f) :
    HilbertBasis ℕ ℝ E := by
  classical
  let w := (exists_hilbertBasis ℝ E).choose
  let b := (exists_hilbertBasis ℝ E).choose_spec.choose
  letI : Countable w := countable_index b (exists_hilbertBasis ℝ E).choose_spec.choose_spec
  letI : Infinite w := by
    constructor
    intro h
    letI := Fintype.ofFinite w
    letI := FiniteDimensional.of_fintype_basis b.toOrthonormalBasis.toBasis
    exact Strips.infinite_dim (FiniteDimensional.of_injective f hf)
  let e : ℕ ≃ w := Classical.choice nonempty_equiv_of_countable
  refine HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_
  rw [e.surjective.range_comp,b.dense_span]
end

section
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

local instance space [CompleteSpace E] : CompleteSpace (PiLp 2 (fun _ : ι => E)) :=
  inferInstanceAs (CompleteSpace (ι → E))

local instance countable [SecondCountableTopology E] :
    SecondCountableTopology (PiLp 2 (fun _ : ι => E)) :=
  inferInstanceAs (SecondCountableTopology (ι → E))

private def repeatL (ι : Type) [Fintype ι] (f : EdgeL →ₗ[ℝ] E) :
    EdgeL →ₗ[ℝ] PiLp 2 (fun _ : ι => E) :=
  (WithLp.linearEquiv 2 ℝ (ι → E)).symm.toLinearMap.comp (LinearMap.pi fun _ => f)

private theorem repeat_inj [Nonempty ι] {f : EdgeL →ₗ[ℝ] E} (hf : Function.Injective f) :
    Function.Injective (repeatL ι f) := by
  intro x y h
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hf (congrArg (fun z => z i) h)
end

attribute [local instance] countable space

private def edgeC : EdgeL →ₗ[ℝ] Lp ℂ 2 ν := Complex.ofRealCLM.compLpₗ 2 ν

private theorem edge_inj : Function.Injective edgeC := by
  intro x y h
  apply Lp.ext
  have q : ∀ᵐ a ∂ν, edgeC x a = Complex.ofReal (x a) := Complex.ofRealCLM.coeFn_compLp x
  rw [h] at q
  filter_upwards [q,Complex.ofRealCLM.coeFn_compLp y] with p u v
  exact Complex.ofReal_injective (u.symm.trans v)

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

def unpack (b : HilbertBasis ℕ ℝ Bulk) : ColumnSpace Bulk ≃ₗᵢ[ℝ] Bundle :=
  let infl := (encodeTo b edgeBasis).toLinearEquiv
  let x := basis (repeatL (Fin 16) infl.toLinearMap) (repeat_inj infl.injective)
  let y := basis (repeatL Bool (repeatL (Fin 8) (repeatL Bool edgeC)))
    (repeat_inj (repeat_inj (repeat_inj edge_inj)))
  encodeTo y x

theorem decode (x : Bundle) : ‖x‖^2 =
    (∑ i : Fin 8, ‖x false i‖^2) + ∑ i : Fin 8, ‖x true i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool, add_comm]
  simp only [PiLp.norm_sq_eq_of_L2]

#print axioms unpack
#print axioms decode
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
