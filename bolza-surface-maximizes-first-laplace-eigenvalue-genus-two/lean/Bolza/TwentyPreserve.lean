import NineteenMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Invariance of the surface measure under orthogonal chart actions

The density in each disk is radial. The chart formula on an embedded
closed disk gives local invariance. Compactness supplies a finite family
of such disks whose interiors cover the surface. -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Set Metric Topology PeriodDisk
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

private theorem disk_invariant (A : ℂ ≃ₗᵢ[ℝ] ℂ) (s : Set ℂ) :
    (∫⁻ z in A '' s, ENNReal.ofReal (Disk.den z)) =
      ∫⁻ z in s, ENNReal.ofReal (Disk.den z) := by
  have emb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  rw [← A.measurePreserving.setLIntegral_comp_emb emb (fun z => ENNReal.ofReal (Disk.den z)) s]
  simp only [Disk.den,A.norm_map]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X}

private theorem in_patch (sys : BolzaSystole p) (charts : ∀ y, Disk.Chart ν (p y))
    (g : X ≃ᵐ X) (x : X) (A : ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : ∀ w, ‖w‖ < 1 → g (p x w) = p (g x) (A w))
    {s : Set X} (hs : MeasurableSet s) (sub : s ⊆ p x '' patch) :
    ν (g '' s) = ν s := by
  let u := p x ⁻¹' s ∩ patch
  have hu : MeasurableSet u := ((charts x).meas hs).inter patch_measurable
  have ub : u ⊆ patch := inter_subset_right
  have au : A '' u ⊆ patch := by
    rintro _ ⟨w,hw,rfl⟩
    simpa only [patch,mem_closedBall,dist_zero_right,A.norm_map] using ub hw
  have eu : p x '' u = s := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_,h',rfl⟩
      exact h'.1
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := sub hy
      exact ⟨z,⟨hy,hz⟩,rfl⟩
  have eq : g '' s = p (g x) '' (A '' u) := by
    rw [← eu,image_image,image_image]
    apply image_congr
    intro z hz
    exact h z (by simpa only [mem_ball,dist_zero_right] using patch_small (ub hz))
  have emb : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  rw [eq,(charts (g x)).area _ (emb.measurableSet_image' hu)
    (au.trans patch_small) ((sys.embedded _).mono au),disk_invariant,
    ← (charts x).area _ hu (ub.trans patch_small) ((sys.embedded _).mono ub),eu]

#print axioms in_patch

variable [BorelSpace X] [CompactSpace X]

theorem preserve
    (centered : Tube.Centered p) (sys : BolzaSystole p) (charts : ∀ y, Disk.Chart ν (p y))
    (g : X ≃ᵐ X)
    (h : ∀ y, ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w, ‖w‖ < 1 → g (p y w) = p (g y) (A w)) :
    MeasurePreserving g (Surface.area ν) (Surface.area ν) := by
  let U (x : X) := interior (p x '' patch)
  have hood (x : X) : U x ∈ 𝓝 x := by
    apply isOpen_interior.mem_nhds
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨e,z,m⟩ := centered.op x
    have k := e.image_mem_nhds z (closedBall_mem_nhds _ radius_pos)
    rw [m,centered.center] at k
    exact k
  obtain ⟨t,cover⟩ := CompactSpace.elim_nhds_subcover U hood
  have inv : MeasurePreserving g.symm ν ν := by
    refine ⟨g.symm.measurable,Measure.ext_of_biUnion_eq_univ
      (s:=U) t.countable_toSet cover ?_⟩
    intro x _
    obtain ⟨A,ha⟩ := h x
    ext s hs
    have meas : MeasurableSet (s ∩ U x) := hs.inter isOpen_interior.measurableSet
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs,
      Measure.map_apply g.symm.measurable meas,g.preimage_symm]
    exact in_patch sys charts g x A ha meas (inter_subset_right.trans interior_subset)
  exact (inv.symm g.symm).smul_measure _

#print axioms preserve
end
end Bolza.Quasi.Mirrors
