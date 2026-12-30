import WNormGram
import MomentSector
import NineteenCodeMoments

/-! # Recovering the individual weight norms from the fifth cubature output

Only the three quadratic coefficients are used. The pointwise sum of
their squared norms is independent of the chart phase. The measure
formula for each tile and the generator actions therefore reduce the
integral to one triangle. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Lens Mirrors Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000
attribute [local instance] Model.meas Model.finite
attribute [local irreducible] Cub.Trace.reg

variable {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)
    {g : Frame m.μ} (w : Fin 3 → Lp ℂ ⊤ m.μ)

def OnBase : Prop :=
  ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    (∑ i, ‖w i (a.chart 0 z)‖^2) =
    ∑ i : Fin 3, ‖Cert.beltrami (Triangle.cpx z) i.val / (Cub.actual.q:ℂ)‖^2

private theorem along_word (law : Weight.Law m.μ g.g (fun i x => w i x)) (v : List (Fin 3)) :
    ∀ᵐ x ∂m.μ, (∑ j, ‖w j (g.act v x)‖^2) = ∑ j, ‖w j x‖^2 := by
  induction v with
  | nil => exact Filter.Eventually.of_forall (fun _ => rfl)
  | cons i v ih =>
    filter_upwards [(g.preserves v).quasiMeasurePreserving.ae (law.energy i),ih] with x e t
    exact e.trans t

theorem all_tiles (reach : Reach a g) (law : Weight.Law m.μ g.g (fun i x => w i x))
    (base : OnBase a w) (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
      (∑ i, ‖w i (a.chart k z)‖^2) =
      ∑ i : Fin 3, ‖Cert.beltrami (Triangle.cpx z) i.val / (Cub.actual.q:ℂ)‖^2 := by
  obtain ⟨v,hv⟩ := reach k
  have he : ∀ᵐ x ∂(Triangle.area Triangle.P Triangle.Q).map (a.chart 0),
      (∑ j, ‖w j (g.act v x)‖^2) = ∑ j, ‖w j x‖^2 := by
    rw [(a.maps 0).map_eq]
    exact ae_restrict_of_ae (along_word w law v)
  filter_upwards [ae_of_ae_map (a.maps 0).measurable.aemeasurable he,base] with z e b
  rw [hv,e,b]

private theorem normalize (x y : ℝ) (test : Cert.muTest = true) :
    Cub.Trace.area x y * 96 *
      (∑ i : Fin 3, ‖Cert.beltrami (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y)))
        i.val / (Cub.actual.q:ℂ)‖^2) = Cub.trial.density 5 x y / Cub.actual.q^2 := by
  rw [Cub.Trace.densityMu]
  simp only [← Cert.mu_eq test,Cub.Trace.meanMu,norm_div,div_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,← Finset.sum_div]
  ring

theorem total (reach : Reach a g) (law : Weight.Law m.μ g.g (fun i x => w i x))
    (base : OnBase a w) (test : Cert.muTest = true) :
    (∑ i, ∫ x, ‖w i x‖^2 ∂m.μ) = Cub.I 5 / Cub.actual.q^2 := by
  let t (i : Fin 3) (x : m.X) := ‖w i x‖^2
  have hi (i : Fin 3) : Integrable (t i) m.μ := sup_square (w i)
  have hd := integrable_finset_sum Finset.univ (f:=t) (fun i _ => hi i)
  have summ := integral_finset_sum Finset.univ (f:=t) (fun i _ => hi i)
  have k := a.valid.lift_ae (ae_all_iff.mpr (all_tiles a w reach law base))
  change (∑ i, ∫ x, t i x ∂m.μ) = _
  rw [← summ,a.tiles.transfer _ hd,Cub.I,← integral_div]
  apply integral_congr_ae
  filter_upwards [k] with x hx
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  have e (j : Fin 96) : (∑ i, t i (a.tiles.atPoint j x y)) =
      ∑ i : Fin 3, ‖Cert.beltrami (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y)))
        i.val / (Cub.actual.q:ℂ)‖^2 := hy j
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_assoc]
  exact normalize x y test

theorem unit (reach : Reach a g) (law : Weight.Law m.μ g.g (fun i x => w i x))
    (base : OnBase a w) (test : Cert.muTest = true) (i : Fin 3) :
    (∫ x, ‖w i x‖^2 ∂m.μ) = 1 := by
  have e := total a w reach law base test
  have n : 3 * Cub.actual.q^2 = Cub.I 5 := Cub.nq_sq
  have pos : 0 < Cub.actual.q := by linarith only [Cub.actual.norms.2.2.1]
  have k : Cub.I 5 / Cub.actual.q^2 = 3 :=
    (div_eq_iff (pow_ne_zero 2 pos.ne')).mpr n.symm
  have h := law.uniform g.mp i
  rw [k] at e
  linarith only [h,e]

theorem upper (reach : Reach a g) (law : Weight.Law m.μ g.g (fun i x => w i x))
    (base : OnBase a w) (i : Fin 3) : ‖w i‖ ≤ 0.5349 := by
  apply bound_sup _ (by norm_num)
  apply of_tiles a
  · exact (Lp.aestronglyMeasurable (w i)).norm.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_Iic (a:=(0.5349:ℝ)))
  intro k
  filter_upwards [all_tiles a w reach law base k,Surface.Layout.full_triangle] with z hz h
  have small : ‖Triangle.cpx z‖^2 ≤ 0.17 := by
    rw [Triangle.radius]
    exact Triangle.bound17 h
  have est := disk_upper _ small _ Cub.actual.beltrami
  unfold rms at est
  rw [← hz] at est
  have one : ‖w i (a.chart k z)‖^2 ≤ ∑ j, ‖w j (a.chart k z)‖^2 :=
    Finset.single_le_sum (f := fun j => ‖w j (a.chart k z)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [one,est]

#print axioms total
#print axioms unit
#print axioms upper
end
end Bolza.Quasi.Weight
