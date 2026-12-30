import SeventeenShortest
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! # Reading infinitesimal displacements in measurable coordinates

Choose a finite cover by unscaled charts. In the first chart containing y,
translate its coordinate for y to zero. The resulting measurable function
of (y,w) reads a centered displacement up to one rotation depending on y.
No regularity of this rotation is needed. -/
namespace Bolza.Tube
open Set Metric MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {p : X → ℂ → X}

private def Readable (p : X → ℂ → X) (U : Set X) : Prop :=
  ∃ D : X × X → ℂ, Measurable D ∧ ∀ y ∈ U, ∃ s : ℂ, s ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), D (y,p y z) = s*z

private theorem Readable.union {U V : Set X} (m : MeasurableSet U)
    (a : Readable p U) (b : Readable p V) : Readable p (U ∪ V) := by
  classical
  obtain ⟨A,ma,ha⟩ := a
  obtain ⟨B,mb,hb⟩ := b
  let S : Set (X × X) := Prod.fst ⁻¹' U
  refine ⟨S.piecewise A B,ma.piecewise (measurable_fst m) mb,?_⟩
  intro y hy
  by_cases h : y ∈ U
  · obtain ⟨s,n,e⟩ := ha y h
    refine ⟨s,n,?_⟩
    filter_upwards [e] with z hz
    rw [piecewise_eq_of_mem _ _ _ (show (y,p y z) ∈ S from h)]
    exact hz
  · obtain ⟨s,n,e⟩ := hb y (hy.resolve_left h)
    refine ⟨s,n,?_⟩
    filter_upwards [e] with z hz
    rw [piecewise_eq_of_not_mem _ _ _ (show (y,p y z) ∉ S from h)]
    exact hz

private theorem Readable.finite (U : X → Set X) (m : ∀ x, MeasurableSet (U x))
    (a : ∀ x, Readable p (U x)) (s : Finset X) : Readable p (⋃ x ∈ s, U x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Readable]; exact ⟨fun _ => 0,measurable_const⟩
  | @insert x s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact Readable.union (m x) (a x) ih

variable [TopologicalSpace X] [BorelSpace X]

private theorem local_read (c : Centered p) (o : X) :
    ∃ U : Set X, IsOpen U ∧ o ∈ U ∧ Readable p U := by
  classical
  obtain ⟨e,h₀,eq⟩ := c.op o
  let U := e.target ∩ e.symm ⁻¹' unitDisk
  have ho : e 0 = o := (congrFun eq 0).trans (c.center o)
  have hU : o ∈ U := by
    rw [← ho]
    exact ⟨e.map_source h₀,show e.symm (e 0) ∈ unitDisk by
      rw [e.left_inv h₀]; exact mem_ball_self one_pos⟩
  let b := e.target.piecewise e.symm (fun _ => (0 : ℂ))
  have mb : Measurable b :=
    e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  let D := fun v : X × X => (b v.2-b v.1)/(1-star (b v.1)*b v.2)
  have md : Measurable D := ((mb.comp measurable_snd).sub (mb.comp measurable_fst)).div
    (measurable_const.sub ((Complex.continuous_conj.measurable.comp
      (mb.comp measurable_fst)).mul (mb.comp measurable_snd)))
  refine ⟨U,e.isOpen_inter_preimage_symm isOpen_ball,hU,D,md,?_⟩
  intro y hy
  have ey : b y = e.symm y := by simp [b,hy.1]
  have byU : b y ∈ unitDisk := ey.symm ▸ hy.2
  have py : p o (b y) = y := by rw [ey,← eq,e.right_inv hy.1]
  obtain ⟨r,hr,move⟩ := c.move o _ byU
  have nr := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
  refine ⟨r⁻¹,inv_ne_zero nr,?_⟩
  have src : b y ∈ e.source := by rw [ey]; exact e.map_target hy.1
  filter_upwards [shift_open byU hr e.source (e.open_source.mem_nhds src)] with z hz
  obtain ⟨w,⟨hw,hball⟩,rfl⟩ := hz
  have t : p y (shift (b y) r w) = p o w := by
    have h := move w hball
    rwa [py] at h
  have ew : b (p o w) = w := by
    rw [← eq]
    simp only [b,piecewise_eq_of_mem _ _ _ (e.map_source hw),e.left_inv hw]
  dsimp only [D]
  rw [t,ew,shift,inv_mul_cancel_left₀ nr]

theorem Centered.read_displacement [CompactSpace X] (c : Centered p) :
    ∃ D : X × X → ℂ, Measurable D ∧ ∀ y, ∃ s : ℂ, s ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), D (y,p y z) = s*z := by
  choose U hU mid read using local_read c
  have cover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,mid x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU cover
  obtain ⟨D,m,e⟩ := Readable.finite U (fun x => (hU x).measurableSet) read s
  exact ⟨D,m,fun y => e y (hs (mem_univ y))⟩

#print axioms Centered.read_displacement
end
end Bolza.Tube
