import Thermal
import SeventeenShift
import SeventeenDeck
import SixteenWeighted

/-! Hyperbolic distance and closed disk separation in the Poincaré model. -/
namespace Bolza.Thermal.Geom
open Real Metric Set PeriodDisk
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

def U := ball (0:ℂ) 1
def rad (s : ℝ) := log ((1 + √s) / (1 - √s))
def d (z : ℂ) := rad (‖z‖^2)
def tile (a : ℂ) := {z | z ∈ U ∧ coshDist a z ≤ cosh 1.5285}

theorem un {z : ℂ} (hz : z ∈ U) : ‖z‖ < 1 := by simpa [U,mem_ball] using hz

theorem pos {z : ℂ} (hz : z ∈ U) : 0 < 1-‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (un hz) (by decide))

theorem formula {z : ℂ} (hz : z ∈ U) :
    0 ≤ d z ∧ cosh (d z) = (1+‖z‖^2)/(1-‖z‖^2) ∧ sinh (d z) = 2*‖z‖/(1-‖z‖^2) := by
  have h := sub_pos.mpr (un hz)
  have p : 0 < 1 + ‖z‖ := by positivity
  rw [d,rad,sqrt_sq (norm_nonneg z)]
  refine ⟨log_nonneg ((le_div_iff₀ h).mpr (by linarith only [norm_nonneg z])),?_⟩
  rw [cosh_eq,sinh_eq,exp_neg,exp_log (div_pos p h),inv_div]
  have e : 1-‖z‖^2 = (1-‖z‖)*(1+‖z‖) := by ring
  rw [e]
  constructor <;> field_simp <;> ring

theorem origin {z : ℂ} (hz : z ∈ U) : coshDist 0 z = cosh (d z) := by
  rw [coshDist,zero_sub,norm_neg,norm_zero,(formula hz).2.1]
  norm_num
  have h := pos hz
  field_simp
  ring

theorem radial_triangle {a z : ℂ} (ha : a ∈ U) (hz : z ∈ U) :
    cosh (d z - d a) ≤ coshDist a z ∧ coshDist a z ≤ cosh (d z + d a) := by
  rw [cosh_sub,cosh_add,(formula ha).2.1,(formula ha).2.2,(formula hz).2.1,
    (formula hz).2.2,coshDist]
  have h := pos ha
  have k := pos hz
  constructor
  · have s := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a z) 2
    rw [sq_abs] at s
    field_simp
    rw [mul_comm (1-‖a‖^2) (1-‖z‖^2),div_le_div_iff_of_pos_right (mul_pos k h)]
    linarith only [s]
  · have s := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a z) 2
    field_simp
    rw [mul_comm (1-‖a‖^2) (1-‖z‖^2),div_le_div_iff_of_pos_right (mul_pos k h)]
    linarith only [s]

theorem near {a z : ℂ} (ha : a ∈ U) (hz : z ∈ tile a) : d z ≤ d a + 1.5285 := by
  have h := cosh_le_cosh.mp ((radial_triangle ha hz.1).1.trans hz.2)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1.5285)] at h
  linarith only [(le_abs_self _).trans h]

theorem central {z : ℂ} (hz : z ∈ U) : z ∈ tile 0 ↔ d z ≤ 1.5285 := by
  simp only [tile,mem_setOf_eq,hz,true_and,origin hz,cosh_le_cosh,
    abs_of_nonneg (formula hz).1,abs_of_pos (by norm_num : (0:ℝ)<1.5285)]

variable {X : Type} {p : X → ℂ → X} {x : X} {z a : ℂ}
theorem far (sys : BolzaSystole p) (ha : a ∈ U) (hz : z ∈ U)
    (ne : a ≠ z) (e : p x a = p x z) : cosh 3.057 < coshDist a z := by
  have b : BddBelow (displacements p) := by
    refine ⟨1,?_⟩
    rintro _ ⟨_,u,w,hu,hw,_,_,rfl⟩
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (mul_pos (pos hu) (pos hw)).le)
  obtain ⟨ℓ,hl,hd⟩ := sys
  have g : cosh 1.5285 < 1 + √2 := by
    rw [cosh_eq,exp_neg,← one_div]
    have h : 1 / exp 1.5285 ≤ 0.21688 := by
      rw [div_le_iff₀ (exp_pos _)]; linarith only [expI.1]
    linarith only [h,expI.2,show 1.4142 ≤ √2 from le_sqrt_of_sq_le (by norm_num)]
  have hh := csInf_le b (show coshDist a z ∈ displacements p from ⟨x,a,z,ha,hz,ne,e,rfl⟩)
  rw [hd] at hh
  refine lt_of_lt_of_le ?_ hh
  rw [← hl,cosh_lt_cosh,abs_of_pos (by norm_num : (0:ℝ)<1.5285),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at g
  rw [cosh_lt_cosh,abs_of_pos (by norm_num : (0:ℝ)<3.057)]
  linarith only [g]

theorem injective (sys : BolzaSystole p) (x : X) : InjOn (p x) (tile 0) := by
  intro a h z k e
  by_contra ne
  have l := (far sys h.1 k.1 ne e).trans_le (radial_triangle h.1 k.1).2
  rw [cosh_lt_cosh,abs_of_pos (by norm_num : (0:ℝ)<3.057),
      abs_of_nonneg (add_nonneg (formula k.1).1 (formula h.1).1)] at l
  linarith only [l,(central k.1).mp k,(central h.1).mp h]

theorem flip (a z : ℂ) : coshDist a z = coshDist z a := by
  rw [coshDist,coshDist,norm_sub_rev,mul_comm (1-‖a‖^2)]

theorem distinct (sys : BolzaSystole p) (mov : Tube.ChangeCenter p) (ha : a ∈ U)
    (hz : z ∈ U) (ne : a ≠ z) (e : p x a = p x z) : Disjoint (tile a) (tile z) := by
  rw [Set.disjoint_left]
  intro u hu hv
  obtain ⟨r,hr,h⟩ := mov x u hu.1
  have mem {b : ℂ} (hb : b ∈ U) (he : u ∈ tile b) : Tube.shift u r b ∈ tile 0 :=
    ⟨Tube.shift_ball hu.1 hr hb,by rw [Tube.shift_dist hu.1 hr hb,flip]; exact he.2⟩
  apply ne
  apply (Tube.shift_bij hu.1 hr).injOn ha hz
  apply injective sys (p x u) (mem ha hu) (mem hz hv)
  exact (h _ ha).trans (e.trans (h _ hz).symm)

#print axioms distinct
end
end Bolza.Thermal.Geom
