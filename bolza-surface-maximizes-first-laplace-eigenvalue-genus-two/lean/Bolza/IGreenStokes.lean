import IGreenPatch
import IGreenBump

/-! # Stokes' theorem on a compact centered surface

For a given form subtract a smooth multiple supported on a small disk.
This does not change the integral, and kills the form on the smaller disk
where the cutoff is one. A finite cover makes the remainder vanish.
-/
namespace Bolza.Poincare.Center
open Complex Filter Topology Metric Tube Crossing Set MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {p : X → ℂ → X} {ν : Measure X} [IsFiniteMeasure ν]
    (c : Centered p) (chart : ∀ x, Disk.Chart ν (p x))

namespace Disks

omit [T2Space X] in
private theorem finite {f : X → ℂ} (h : Regular c f) :
    Integrable (scalar c f) ν :=
  h.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include chart in
theorem global {f : X → ℂ} (h : Regular c f) :
    ∫ y, scalar c f y ∂ν = 0 := by
  classical
  choose b r R pr hr hR inj sm one zero using cutoff c
  let U := fun x => { y | b x y = 1 }
  have cover : (univ : Set X) ⊆ ⋃ x, interior (U x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (one x)⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  have aux (s : Finset X) : ∀ g, Regular c g →
      (∀ y, (∀ x ∈ s, b x y ≠ 1) → g y = 0) → ∫ y, scalar c g y ∂ν = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro g _ hg
      have z : scalar c g = fun _ => 0 := by
        funext y
        exact scalar_zero c (Eventually.of_forall fun w => hg w (by simp))
      rw [z]
      simp
    | @insert x s _ ih =>
      intro g a k
      have m := a.mul (sm x)
      have b0 : ∫ y, scalar c (b x*g) y ∂ν = 0 := by
        apply small m x (chart x) (pr x) (hr x) (hR x) (inj x)
        intro y hy
        rw [Pi.mul_apply,zero x y hy,zero_mul]
      have w : ∀ y, (∀ i ∈ s, b i y ≠ 1) → (g-b x*g) y = 0 := by
        intro y hy
        rw [Pi.sub_apply,Pi.mul_apply]
        by_cases e : b x y = 1
        · rw [e,one_mul,sub_self]
        · have z := k y (by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | q
            · exact e
            · exact hy i q)
          rw [z,mul_zero,sub_zero]
      have e := ih _ (a.sub m) w
      rwa [scalar_sub a m,integral_sub (finite c a) (finite c m),b0,sub_zero] at e
  apply aux S f h
  intro y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hS (mem_univ y))
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  exact (hy x m (show y ∈ U x from interior_subset hm)).elim

end Disks

open Disks

include chart in
theorem stokes_of_charts : Stokes c ν := by
  intro ω h t
  let f := fun x => ω x 0
  have a (x : X) : ω x =ᶠ[𝓝 0] diskForm c f x := t x
  have m : Regular c f := fun x => (h x).congr_of_eventuallyEq (a x).symm
  have e : (fun x => (lower (ω x) 0).re) = scalar c f := by
    funext x
    simp only [scalar,lower,D,(a x).fderiv_eq]
  rw [e]
  exact ⟨Disks.finite c m,Disks.global c chart m⟩

include chart in
theorem stokes_scaled_of_charts (a : ENNReal) (ha : a ≠ ⊤) :
    Stokes c (a • ν) := by
  intro ω h t
  obtain ⟨i,e⟩ := stokes_of_charts c chart ω h t
  refine ⟨i.smul_measure ha,?_⟩
  rw [integral_smul_measure,e,smul_zero]

#print axioms stokes_of_charts
#print axioms stokes_scaled_of_charts
end
end Bolza.Poincare.Center
