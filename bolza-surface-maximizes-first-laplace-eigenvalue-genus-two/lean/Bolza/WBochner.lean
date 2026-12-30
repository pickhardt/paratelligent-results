import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The holomorphic projection in the weak formulation

For quadratic differentials the test fields have weight one. The formal
adjoint of the lowering operator acts on these tests. The integrated
Bochner identity gives its lower bound. Working over the reals allows
orientation-reversing generators to act by linear isometries too.

There is no closed-range hypothesis. Orthogonality to every formal adjoint
defines the weak kernel, and a pairing estimate on the adjoint range
extends by continuity to its closure. -/

namespace Bolza
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- The test domain, the formal adjoint and the estimate supplied by
the integrated Bochner identity. -/
structure Lowering (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  tests : Submodule ℝ F
  adj : tests →ₗ[ℝ] E
  bochner : ∀ t : tests, ‖(t : F)‖^2 ≤ 2 * ‖adj t‖^2

namespace Lowering
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The commutator and the two integrations by parts establish the
Bochner estimate. The tests need only be in the indicated domains. -/
def ofCommutator (D : Submodule ℝ F) (A : D →ₗ[ℝ] E)
    (B : D → G) (L R : D → F)
    (left : ∀ t : D, ⟪L t,(t : F)⟫_ℝ = ⟪A t,A t⟫_ℝ)
    (right : ∀ t : D, ⟪R t,(t : F)⟫_ℝ = ⟪B t,B t⟫_ℝ)
    (law : ∀ t : D, L t = R t + (1 / 2 : ℝ) • (t : F)) :
    Lowering E F where
  tests := D
  adj := A
  bochner := by
    intro t
    have h := left t
    rw [law t,inner_add_left,right t,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    linarith only [h,sq_nonneg ‖B t‖]

variable (d : Lowering E F)

/-- The distributional lowering equation tested on the common core. -/
def Weak (u : E) (r : F) : Prop :=
  ∀ t : d.tests, ⟪u,d.adj t⟫_ℝ = ⟪r,(t : F)⟫_ℝ

abbrev harmonic : Submodule ℝ E := (LinearMap.range d.adj)ᗮ

theorem harmonic_iff (u : E) : u ∈ d.harmonic ↔ d.Weak u 0 := by
  rw [harmonic,Submodule.mem_orthogonal']
  constructor
  · intro h t
    rw [h _ (LinearMap.mem_range_self d.adj t),inner_zero_left]
  · rintro h _ ⟨t,rfl⟩
    rw [h t,inner_zero_left]

theorem adjoint_bound (t : d.tests) : ‖(t : F)‖ ≤ Real.sqrt 2 * ‖d.adj t‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact d.bochner t

theorem pairing (u : E) (r : F) (h : d.Weak u r)
    (v : E) (hv : v ∈ (LinearMap.range d.adj).topologicalClosure) :
    ⟪u,v⟫_ℝ ≤ Real.sqrt 2 * ‖r‖ * ‖v‖ := by
  change v ∈ closure (LinearMap.range d.adj : Set E) at hv
  refine le_on_closure (f := fun w => ⟪u,w⟫_ℝ) (g := fun w => Real.sqrt 2 * ‖r‖ * ‖w‖)
    ?_ (continuous_const.inner continuous_id).continuousOn
    (continuous_const.mul continuous_norm).continuousOn hv
  rintro _ ⟨t,rfl⟩
  dsimp only
  rw [h t]
  calc
    _ ≤ ‖r‖ * ‖(t : F)‖ := real_inner_le_norm _ _
    _ ≤ ‖r‖ * (Real.sqrt 2 * ‖d.adj t‖) :=
      mul_le_mul_of_nonneg_left (d.adjoint_bound t) (norm_nonneg _)
    _ = _ := by ring

variable [CompleteSpace E]

/-- The orthogonal projection onto the weak kernel. -/
def project : E →ₗ[ℝ] E :=
  d.harmonic.subtype.comp d.harmonic.orthogonalProjection.toLinearMap

theorem project_mem (u : E) : d.project u ∈ d.harmonic :=
  (d.harmonic.orthogonalProjection u).property

theorem defect_mem (u : E) : u - d.project u ∈ d.harmonicᗮ :=
  Submodule.sub_orthogonalProjection_mem_orthogonal u

theorem error (u : E) (r : F) (h : d.Weak u r) :
    ‖u - d.project u‖ ≤ Real.sqrt 2 * ‖r‖ := by
  have hd := d.defect_mem u
  have hc : u - d.project u ∈ (LinearMap.range d.adj).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact hd
  have eq : ⟪u,u - d.project u⟫_ℝ = ‖u - d.project u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,
      Submodule.inner_right_of_mem_orthogonal (d.project_mem u) hd,sub_zero]
  have k := d.pairing u r h _ hc
  rw [eq,sq] at k
  rcases (norm_nonneg (u - d.project u)).eq_or_lt with z|pos
  · rw [← z]
    positivity
  exact le_of_mul_le_mul_right k pos

theorem commutes (g : E ≃ₗᵢ[ℝ] E)
    (hg : ∀ x, g x ∈ d.harmonic ↔ x ∈ d.harmonic) (u : E) :
    g (d.project u) = d.project (g u) := by
  symm
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    ((hg _).mpr (d.project_mem u)) ?_
  intro y hy
  obtain ⟨x,rfl⟩ := g.surjective y
  rw [← g.map_sub,g.inner_map_map]
  exact Submodule.inner_left_of_mem_orthogonal ((hg _).mp hy) (d.defect_mem u)

theorem signed (g : E ≃ₗᵢ[ℝ] E)
    (hg : ∀ x, g x ∈ d.harmonic ↔ x ∈ d.harmonic)
    {u v : E} {a : ℝ} (law : g u = a • v) :
    g (d.project u) = a • d.project v := by
  rw [d.commutes g hg,law,map_smul]

#print axioms ofCommutator
#print axioms error
#print axioms signed
end Lowering
end
end Bolza
