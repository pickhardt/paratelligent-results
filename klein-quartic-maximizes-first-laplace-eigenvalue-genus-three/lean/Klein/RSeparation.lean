import RWindow

/-! The hyperbolic diameter bound on the closed window is strictly
smaller than the assumed separation of distinct deck translates.
The same scale factor occurs in the transformed boundary function
and in each variable of the squared chord length. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

namespace Motion
variable (f : Motion)

def scaleAt (z : ℂ) := (1-‖f.origin‖^2)/‖f.den z‖^2

theorem scaleAt_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < f.scaleAt z :=
  div_pos f.gap (pow_pos (norm_pos_iff.mpr (f.den_ne hz)) _)

theorem boundaryScale {z : ℂ} (hz : ‖z‖ < 1) :
    1-‖f.atZ z‖^2 = f.scaleAt z * (1-‖z‖^2) := by
  have hn : ‖f.den z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (f.den_ne hz))
  have q : ‖f.den z‖^2 - ‖f.origin + f.phase*z‖^2 =
      (1-‖f.origin‖^2)*(1-‖f.phase*z‖^2) := by
    apply Complex.ofReal_injective
    simp only [den,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,←mulbar,
      map_add,map_one,map_mul,starRingEnd_self_apply]
    ring
  rw [norm_mul,f.unit,one_mul,←f.mul_at hz,norm_mul,mul_pow] at q
  rw [scaleAt,div_mul_eq_mul_div,eq_div_iff hn,←q]
  ring

theorem chordScale {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖f.atZ z-f.atZ w‖^2 = (f.scaleAt z*f.scaleAt w)*‖z-w‖^2 := by
  have e : f.den z*f.den w*(f.atZ z-f.atZ w) =
      ((1-‖f.origin‖^2:ℝ):ℂ)*f.phase*(z-w) := by
    rw [mul_sub,mul_assoc _ _ (f.atZ w),f.mul_at hw,mul_comm (f.den z) (f.den w),
      mul_assoc _ _ (f.atZ z),f.mul_at hz,Complex.ofReal_sub,Complex.ofReal_one,←mulbar]
    unfold den
    ring
  have t := congrArg (fun x : ℂ => ‖x‖^2) e
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos f.gap,f.unit,mul_one,
    mul_pow] at t
  have hn : ‖f.den z‖^2 * ‖f.den w‖^2 ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (f.den_ne hz)))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (f.den_ne hw)))
  rw [scaleAt,scaleAt,div_mul_div_comm,div_mul_eq_mul_div,eq_div_iff hn,mul_comm, t,sq]

theorem window_bound {z w : ℂ} (hz : ‖z‖ ≤ 0.753) (hw : ‖w‖ ≤ 0.753) :
    ‖f.atZ z-f.atZ w‖^2 < (121:ℝ)/10*((1-‖f.atZ z‖^2)*(1-‖f.atZ w‖^2)) := by
  have uz := hz.trans_lt (by norm_num : (0.753:ℝ)<1)
  have uw := hw.trans_lt (by norm_num : (0.753:ℝ)<1)
  have fac : 0 < f.scaleAt z*f.scaleAt w := mul_pos (f.scaleAt_pos uz) (f.scaleAt_pos uw)
  have b : ‖z-w‖^2 < (121:ℝ)/10*((1-‖z‖^2)*(1-‖w‖^2)) := by
    have a : 1 - (0.753:ℝ)^2 ≤ 1-‖z‖^2 :=
      sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) _
    have d : 1 - (0.753:ℝ)^2 ≤ 1-‖w‖^2 :=
      sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) _
    have j := mul_le_mul a d (by norm_num) ((by norm_num : 0 ≤ 1 - (0.753:ℝ)^2).trans a)
    have k := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le z w).trans (add_le_add hz hw)) 2
    linarith only [j,k]
  rw [f.chordScale uz uw,f.boundaryScale uz,f.boundaryScale uw]
  convert mul_lt_mul_of_pos_left b fac using 1
  ring

theorem injective_at {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (e : f.atZ z = f.atZ w) : z = w := by
  by_contra ne
  have h : 0 < ‖f.atZ z-f.atZ w‖^2 := by
    rw [f.chordScale hz hw]
    exact mul_pos (mul_pos (f.scaleAt_pos hz) (f.scaleAt_pos hw))
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _)
  simp [e] at h

end Motion

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

def Separated : Prop :=
  ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → Related r.cover.deck x y → x ≠ y →
    (121:ℝ)/10 * ((1-‖x‖^2)*(1-‖y‖^2)) ≤ ‖x-y‖^2

theorem window_injective (sep : r.Separated) (x : S) :
    Set.InjOn (r.window x) (closedBall (0:ℂ) 0.753) := by
  intro z hz w hw e
  simp only [mem_closedBall,dist_zero_right] at hz hw
  have uz := hz.trans_lt (by norm_num : (0.753:ℝ)<1)
  have uw := hw.trans_lt (by norm_num : (0.753:ℝ)<1)
  rw [r.window_in x uz,r.window_in x uw,ofCone_eq] at e
  have p := r.site_in x uz
  have q := r.site_in x uw
  have t := (r.cover.fibers _ _ p q).mp e
  have dz : ‖direct (a.light x) z‖ ≤ 0.753 := by rwa [direct_norm]
  have dw : ‖direct (a.light x) w‖ ≤ 0.753 := by rwa [direct_norm]
  have b := (r.frame x).window_bound dz dw
  rw [r.frame_site x uz,r.frame_site x uw] at b
  have eq : r.site x z = r.site x w := by
    by_contra ne
    exact (not_le_of_gt b) (sep _ _ p q t ne)
  apply (direct (a.light x)).injective
  apply (r.frame x).injective_at (by rwa [direct_norm]) (by rwa [direct_norm])
  rwa [r.frame_site x uz,r.frame_site x uw]

#print axioms window_injective
end Layout
end
end Klein.Stability.Tiles.Triangulation
