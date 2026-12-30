import FSStretch
import CSBridge

/-! Normalize the pointed reference disk by the actual coframe. -/
namespace Klein.Hexagonal.Stretch
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open scoped ComplexConjugate Topology
variable {u : UpperUniformization} {g : ℝ} {X : Type} [MetricSpace X]
  {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def linearFrame (b : ℝ) (a : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun v := (b : ℂ) * (2*v + Stability.shear a (2*v))
  map_add' v z := by simp only [Stability.shear,mul_add,map_add];ring
  map_smul' t v := by simp only [Stability.shear,Complex.real_smul,map_mul,Complex.conj_ofReal,RingHom.id_apply];ring

theorem linearFrame_det (b : ℝ) (a : ℂ) :
    (linearFrame b a).det = 4 * Coframe.area b a := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp [linearFrame,Coframe.area,Coframe.first,Coframe.second,Coframe.det,Stability.shear]
  ring

theorem linearFrame_dual {b : ℝ} {a : ℂ} (pb : 0 < b) (ha : ‖a‖ < 1) (z : ℂ) :
    linearFrame b a (Coframe.dual b a z / 2) = z := by
  change (b:ℂ) * (2*_ + Stability.shear _ (2*_)) = _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact (Coframe.inverse pb ha z).symm

def normalize {b : ℝ} {a : ℂ} (pb : 0 < b) (ha : ‖a‖ < 1) : ℂ ≃L[ℝ] ℂ :=
  let hs : Function.Surjective (linearFrame b a) :=
    fun z => ⟨_,linearFrame_dual pb ha z⟩
  (LinearEquiv.ofBijective (linearFrame b a)
    ⟨(LinearMap.injective_iff_surjective).mpr hs,hs⟩).toContinuousLinearEquiv

theorem normalize_dual {b : ℝ} {a : ℂ} (pb : 0 < b) (ha : ‖a‖ < 1) (z : ℂ) :
    2 * (normalize pb ha).symm z = Coframe.dual b a z := by
  have k : (normalize pb ha).symm z = Coframe.dual b a z / 2 := by
    apply (normalize pb ha).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (linearFrame_dual pb ha z).symm
  rw [k,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]

def point (s : ScalarInputs u g) (x : Faces) (z : ℂ) :=
  u.p (upperPoint (centerChart s x z))

theorem point_zero (s : ScalarInputs u g) (x : Faces) : point s x 0 = u.placeMap x := by
  rw [point,centerChart_0]
  rfl

open private right_inverse regular twice from XTransfer
theorem point_around (s : ScalarInputs u g) (x : Faces) : Around (point s x) := by
  let f := (s.analysis.realized u).tiling.chambers.layout.frame x
  let b := (item x.1).sign
  obtain ⟨q,hq⟩ := right_inverse f
  let a : ℂ → ℂ := fun z => direct b (q.atZ z)
  have n : ‖f.origin‖ < 1 := f.inside
  have z : a f.origin = 0 := by
    have h : q.atZ f.origin = 0 := by
      apply f.injective_at (q.maps n) (by simp)
      rw [hq _ n,f.zero]
    simp [a,h]
  have c : ContinuousAt a f.origin := (regular b q _ n).continuousAt
  intro V hV
  have m : a ⁻¹' V ∩ ball (0:ℂ) 1 ∈ 𝓝 f.origin :=
    inter_mem (c.preimage_mem_nhds (z.symm ▸ hV)) (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr n))
  obtain ⟨U,sub,o,u0⟩ := _root_.mem_nhds_iff.mp m
  have g := u.data.disk.uniformizer.open_image U o (sub.trans inter_subset_right)
  have aa : u.data.disk.uniformizer.mapDisk '' U ⊆ point s x '' V := by
    rintro _ ⟨t,ht,rfl⟩
    have nt := mem_ball_zero_iff.mp (sub ht).2
    refine ⟨a t,(sub ht).1,?_⟩
    change u.p (upperPoint (f.atZ (direct b (direct b (q.atZ t))))) = _
    rw [twice,hq _ nt,u.data.disk.reads _ nt]
    rfl
  apply mem_of_superset (g.mem_nhds _) aa
  refine ⟨f.origin,u0,?_⟩
  rw [u.data.disk.reads _ n]
  change _ = u.p (upperPoint (f.atZ (direct b 0)))
  rw [map_zero,f.zero]
  rfl

#print axioms point_around
end
end Klein.Hexagonal.Stretch
