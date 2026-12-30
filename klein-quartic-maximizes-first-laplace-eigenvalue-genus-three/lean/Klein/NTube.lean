import NProfile
import CRRecenter

/-! # Tube functions as sums over the group
A profile around a closed geodesic is a sum over the preimages in one period of
the cylinder. In the plane it is a locally finite sum over the group, so it is
continuously differentiable off a null set of seams and locally Lipschitz. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Torus (box)
open Spline.Cylinder (Divergence)
open Spline.Deck.Patches (Fermi.root Fermi.plane)
open Spline.Deck.Patches.Window (long rot rotate chart band eval wrap)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)

instance cyclesBorel (H : Homology G) : MeasurableSpace H.cycles.toFamily.Point := S.borel

/-- The coordinates of a point relative to the `i`-th geodesic. -/
def along (i : ℕ) : V → V := (tube G i).symm

open Classical in
/-- One period of the profile, starting at `s`. -/
def layer (i : ℕ) (s : ℝ) (f : Spline.Field) (w : V) : ℝ :=
  if (along G i w).2 ∈ Ico s (s+l i) then wave f (along G i w).1 else 0

theorem period (H : Homology G) (i : ℕ) (x t : ℝ) (n : ℤ) :
    S.project (tube G i (x,t-n • l i)) = S.project (tube G i (x,t)) := by
  rw [tube_project,tube_project]
  exact (wrap (C := G.family) H.frames.recenter i x).sub_zsmul_eq n

/-- The preimages in one period starting at `s`. -/
def sheetSet (i : ℕ) (s : ℝ) (x : S.Point) : Set V :=
  {p | p.1 ∈ band ∧ p.2 ∈ Ico s (s+l i) ∧ S.project (tube G i p) = x}

theorem sheet_shift (H : Homology G) (i : ℕ) (s : ℝ) (x : S.Point) :
    BijOn (fun p : V => (p.1,toIcoMod (G.positive i) s p.2)) (sheetSet G i 0 x) (sheetSet G i s x) := by
  have back (a : ℝ) {t : ℝ} (ht : t ∈ Ico a (a+l i)) (b : ℝ) :
      toIcoMod (G.positive i) a (toIcoMod (G.positive i) b t) = t := by
    rw [toIcoMod_toIcoMod,(toIcoMod_eq_self (G.positive i)).mpr ht]
  have maps (a b : ℝ) : MapsTo (fun p : V => (p.1,toIcoMod (G.positive i) b p.2)) (sheetSet G i a x) (sheetSet G i b x) := by
    rintro ⟨r,t⟩ ⟨h1,_,h3⟩
    exact ⟨h1,toIcoMod_mem_Ico _ _ _,(period G H i r t _).trans h3⟩
  refine InvOn.bijOn (f' := fun p : V => (p.1,toIcoMod (G.positive i) 0 p.2)) ⟨?_,?_⟩ (maps 0 s) (maps s 0)
  · rintro ⟨r,t⟩ h
    exact Prod.ext rfl (back 0 h.2.1 s)
  · rintro ⟨r,t⟩ h
    exact Prod.ext rfl (back s h.2.1 0)

theorem sheet_group (i : ℕ) (s : ℝ) (v : V) :
    BijOn (fun γ : S.Δ => along G i (γ • v)) {γ | (along G i (γ • v)).1 ∈ band ∧ (along G i (γ • v)).2 ∈ Ico s (s+l i)}
      (sheetSet G i s (S.project v)) := by
  refine ⟨fun γ h => ⟨h.1,h.2,?_⟩,?_,?_⟩
  · change S.project (tube G i ((tube G i).symm (γ • v))) = _
    rw [(tube G i).apply_symm_apply]
    exact ((S.project_eq _ _).mpr ⟨γ,rfl⟩).symm
  · intro γ _ δ _ e
    have k : γ • v = δ • v := (tube G i).symm.injective e
    have : (δ⁻¹*γ) • v = v := by rw [mul_smul,k,inv_smul_smul]
    exact (inv_mul_eq_one.mp (G.free_plane _ _ this)).symm
  · rintro p ⟨h1,h2,h3⟩
    obtain ⟨γ,hγ⟩ := (S.project_eq _ _).mp h3.symm
    have e : along G i (γ • v) = p := by rw [hγ]; exact (tube G i).symm_apply_apply p
    exact ⟨γ,by change _ ∧ _; rw [e]; exact ⟨h1,h2⟩,e⟩

theorem layer_sum (H : Homology G) {μ : Measure S.Point} (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel μ) (i : ℕ) (hi : l i/2 ∈ box)
    (f : Spline.Field) (s : ℝ) (v : V) : B.single i hi f (S.project v) = ∑ᶠ γ : S.Δ, layer G i s f (γ • v) := by
  have a : (↑(B.A i hi (S.project v)) : Set V) = sheetSet G i 0 (S.project v) := by
    ext p
    rw [Finset.mem_coe,B.member hi,sheetSet,mem_setOf_eq,zero_add,tube_project]; rfl
  calc B.single i hi f (S.project v) = ∑ᶠ p ∈ (↑(B.A i hi (S.project v)) : Set V), eval f p.1 :=
        (finsum_mem_coe_finset _ _).symm
    _ = ∑ᶠ p ∈ sheetSet G i s (S.project v), eval f p.1 := by
        rw [a]; exact finsum_mem_eq_of_bijOn _ (sheet_shift G H i s _) fun _ _ => rfl
    _ = ∑ᶠ γ ∈ {γ : S.Δ | (along G i (γ • v)).1 ∈ band ∧ (along G i (γ • v)).2 ∈ Ico s (s+l i)}, eval f (along G i (γ • v)).1 :=
        (finsum_mem_eq_of_bijOn _ (sheet_group G i s v) fun _ _ => rfl).symm
    _ = _ := by
        rw [finsum_mem_def]
        refine finsum_congr fun γ => ?_
        classical
        let W : Set S.Δ := {γ | (along G i (γ • v)).1 ∈ band ∧ (along G i (γ • v)).2 ∈ Ico s (s+l i)}
        unfold layer wave
        by_cases q : (along G i (γ • v)).2 ∈ Ico s (s+l i)
        · by_cases p : (along G i (γ • v)).1 ∈ band
          · rw [if_pos q,if_pos p]; exact indicator_of_mem (s := W) ⟨p,q⟩ _
          · rw [if_pos q,if_neg p]; exact indicator_of_not_mem (s := W) (fun k => p k.1) _
        · rw [if_neg q]; exact indicator_of_not_mem (s := W) (fun k => q k.2) _

/-- Only finitely many translates of the tube meet a neighbourhood. -/
theorem layer_finite (h : S.Discrete) (i : ℕ) (v : V) : ∃ J : Finset S.Δ, ∃ U ∈ 𝓝 v, ∀ w ∈ U, ∀ γ ∉ J,
    ∀ s ∈ Icc 0 (l i), ∀ f, layer G i s f (γ • w) = 0 := by
  haveI := h.plane
  obtain ⟨K,hK,hv⟩ := exists_compact_mem_nhds v
  have hT : IsCompact (tube G i '' (band ×ˢ Icc 0 (2*l i))) :=
    (isCompact_Icc.prod isCompact_Icc).image (tube G i).continuous
  have fin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := S.Δ) hK hT
  refine ⟨fin.toFinset,K,hv,fun w hw γ hγ s hs f => ?_⟩
  by_contra n
  apply hγ
  rw [Finite.mem_toFinset]
  refine Nonempty.ne_empty ⟨γ • w,⟨w,hw,rfl⟩,along G i (γ • w),?_,(tube G i).apply_symm_apply _⟩
  unfold layer at n
  split at n
  · rename_i m
    refine ⟨by_contra fun k => n (if_neg k),hs.1.trans m.1,?_⟩
    linarith [m.2,hs.2]
  · exact (n rfl).elim

theorem time_smooth : ContDiff ℝ 1 (time : V → ℝ) := by
  have e : (time : V → ℝ) = fun p => √(1+p.1^2+p.2^2) := by funext p; unfold time; rfl
  rw [e]
  exact ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)).sqrt fun p => by positivity

theorem shift_smooth (F : Motion) : ContDiff ℝ 1 (Riemann.shift G.chart F) :=
  contDiff_snd.comp (F.L.contDiff.comp (time_smooth.prodMk contDiff_id))

theorem along_first (i : ℕ) (w : V) : (along G i w).1 = (Riemann.shift G.chart (motionOf (axis_lorentz G i).symm) w).1 := rfl

/-- Away from its seams a layer is continuously differentiable. -/
theorem layer_smooth (i : ℕ) (s : ℝ) {f j b : Spline.Field} (d : Divergence f j b) {w : V}
    (h1 : (along G i w).2 ≠ s) (h2 : (along G i w).2 ≠ s+l i) : ContDiffAt ℝ 1 (layer G i s f) w := by
  have c : Continuous fun w => (along G i w).2 := continuous_snd.comp (tube G i).symm.continuous
  by_cases m : (along G i w).2 ∈ Ioo s (s+l i)
  · have k : ContDiff ℝ 1 fun w => wave f (along G i w).1 :=
      (wave_diff d).comp (g := wave f) (f := fun w => (Riemann.shift G.chart (motionOf (axis_lorentz G i).symm) w).1)
        (contDiff_fst.comp (shift_smooth G (motionOf (axis_lorentz G i).symm)))
    refine k.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds m)] with z hz
    exact if_pos ⟨le_of_lt hz.1,hz.2⟩
  · have o : (along G i w).2 ∈ (Icc s (s+l i))ᶜ := fun q => m ⟨lt_of_le_of_ne q.1 (Ne.symm h1),lt_of_le_of_ne q.2 h2⟩
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds o)] with z hz
    exact if_neg fun q => hz ⟨q.1,q.2.le⟩

theorem layer_local (h : S.Discrete) (H : Homology G) {μ : Measure S.Point} (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel μ) (i : ℕ)
    (hi : l i/2 ∈ box) {f j b : Spline.Field} (d : Divergence f j b) (v : V) (s : ℝ) (hs : s ∈ Icc 0 (l i))
    (seam : ∀ γ : S.Δ, (along G i (γ • v)).2 ≠ s ∧ (along G i (γ • v)).2 ≠ s+l i) :
    ∃ J : Finset S.Δ, (B.single i hi f ∘ S.project =ᶠ[𝓝 v] fun w => ∑ γ ∈ J, layer G i s f (γ • w)) ∧
      (∀ γ ∉ J, ∀ᶠ w in 𝓝 v, layer G i s f (γ • w) = 0) ∧
      ∀ γ : S.Δ, ContDiffAt ℝ 1 (fun w => layer G i s f (γ • w)) v := by
  obtain ⟨J,U,hU,z⟩ := layer_finite G h i v
  refine ⟨J,?_,fun γ hγ => ?_,fun γ => ?_⟩
  · filter_upwards [hU] with w hw
    refine (layer_sum G H B i hi f s w).trans (finsum_eq_sum_of_support_subset _ ?_)
    intro γ hγ
    by_contra n
    exact hγ (z w hw γ n s hs f)
  · filter_upwards [hU] with w hw using z w hw γ hγ s hs f
  · exact (layer_smooth G i s d (seam γ).1 (seam γ).2).comp v (shift_smooth G (G.rotate γ)).contDiffAt

/-- Tube functions are locally Lipschitz. -/
theorem single_tame (h : S.Discrete) (H : Homology G) {μ : Measure S.Point} (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel μ) (i : ℕ)
    (hi : l i/2 ∈ box) {f j b : Spline.Field} (d : Divergence f j b) : Tame S (B.single i hi f) := by
  intro v
  obtain ⟨J,U,hU,z⟩ := layer_finite G h i v
  let bad : Set ℝ := ⋃ γ ∈ J, {(along G i (γ • v)).2,(along G i (γ • v)).2-l i}
  have hb : bad.Finite := J.finite_toSet.biUnion fun γ _ => (finite_singleton _).insert _
  obtain ⟨s,hs,out⟩ := ((Ioo_infinite (G.positive i)).diff hb).nonempty
  have good (γ : S.Δ) (hγ : γ ∈ J) : (along G i (γ • v)).2 ≠ s ∧ (along G i (γ • v)).2 ≠ s+l i := by
    constructor <;> intro e <;> apply out <;> refine mem_iUnion₂.mpr ⟨γ,hγ,?_⟩
    · exact .inl e.symm
    · exact .inr (by rw [mem_singleton_iff,e]; ring)
  have c : ContDiffAt ℝ 1 (B.single i hi f ∘ S.project) v := by
    have t : ContDiffAt ℝ 1 (fun w => ∑ γ ∈ J, layer G i s f (γ • w)) v :=
      ContDiffAt.sum fun γ hγ => (layer_smooth G i s d (good γ hγ).1 (good γ hγ).2).comp v (shift_smooth G (G.rotate γ)).contDiffAt
    refine t.congr_of_eventuallyEq ?_
    filter_upwards [hU] with w hw
    refine (layer_sum G H B i hi f s w).trans (finsum_eq_sum_of_support_subset _ ?_)
    intro γ hγ
    by_contra n
    exact hγ (z w hw γ n s ⟨hs.1.le,hs.2.le⟩ f)
  obtain ⟨K,t,ht,hl⟩ := c.exists_lipschitzOnWith
  exact ⟨K,t,ht,hl⟩

#print axioms layer_sum
#print axioms single_tame
end
end Klein.Fuchs
