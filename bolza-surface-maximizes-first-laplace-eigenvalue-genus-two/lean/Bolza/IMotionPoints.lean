import GeoFibration
import IMotionCover

/-! # The wide family as a two-chart quotient

A point of the affine locus carries the parameter in its first
coordinate. The reciprocal chart adds one point to each fiber. -/
namespace Bolza.Geo.WideFamily
open PC.Wide PC.Wide.Parameters TwoCharts Set
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev WDisk := Metric.ball (0:ℂ) 1.2

def axis (u : unitInterval) : WDisk :=
  ⟨((u:ℝ):ℂ), by
    rw [WDisk,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
    exact u.property.2.trans_lt (by norm_num)⟩

theorem axis_continuous : Continuous axis :=
  (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

abbrev Zone := Point WDisk

inductive Total (a : Parameters) where
  | finite (u : points WDisk a.poly)
  | north (z : WDisk)

variable (a : Parameters)

def view : Total a → WDisk × Option (ℂ × ℂ)
  | .finite u => (u.val.1,some u.val.2)
  | .north z => (z,none)

def proj (t : Total a) : WDisk := (view a t).1

def affine (u : Zone) : Total a := by
  classical
  exact if h : u ∈ points WDisk a.poly then .finite ⟨u,h⟩ else .north u.1

def infinity (u : Zone) : Total a :=
  if u.2.1 = 0 then .north u.1 else affine a (change u)

theorem affine_at (u : Zone) (hu : u ∈ points WDisk a.poly) :
    affine a u = Total.finite ⟨u,hu⟩ := by
  simp [affine,hu]

theorem view_affine (u : Zone) (hu : u ∈ points WDisk a.poly) :
    view a (affine a u) = (u.1,some u.2) := by rw [affine_at a u hu]; rfl

theorem affine_inj {u v : Zone} (hu : u ∈ points WDisk a.poly)
    (hv : v ∈ points WDisk a.poly) (e : affine a u = affine a v) : u = v := by
  rw [affine_at a u hu,affine_at a v hv,Total.finite.injEq] at e
  exact congrArg Subtype.val e

theorem affine_proj (u : Zone) : proj a (affine a u) = u.1 := by
  unfold affine
  split <;> rfl

theorem infinity_proj (u : Zone) : proj a (infinity a u) = u.1 := by
  unfold infinity
  split
  · rfl
  · rw [affine_proj]; rfl

theorem to_second (u : Zone) (hu : u ∈ points WDisk a.poly) (h : u.2.1 ≠ 0) :
    change u ∈ points WDisk a.reciprocalFamily :=
  a.to_reciprocal u.1 u.2.1 u.2.2 h hu

theorem to_first (u : Zone) (hu : u ∈ points WDisk a.reciprocalFamily) (h : u.2.1 ≠ 0) :
    change u ∈ points WDisk a.poly :=
  a.from_reciprocal u.1 u.2.1 u.2.2 h hu

theorem change_twice (u : Zone) (h : u.2.1 ≠ 0) : change (change u) = u := by
  simp only [change,inv_inv,show u.2.2/u.2.1^3/(u.2.1⁻¹)^3 = u.2.2 by field_simp]

theorem from_second (u : Zone) (h : u.2.1 ≠ 0) :
    infinity a u = affine a (change u) := if_neg h

theorem from_first (u : Zone) (h : u.2.1 ≠ 0) :
    affine a u = infinity a (change u) := by
  rw [from_second _ _ (inv_ne_zero h),change_twice _ h]

theorem overlap (u : Zone) (hu : u ∈ points WDisk a.poly)
    (v : Zone) (hv : v ∈ points WDisk a.reciprocalFamily)
    (eq : affine a u = infinity a v) : u.2.1 ≠ 0 ∧ v.2.1 ≠ 0 := by
  by_cases h : v.2.1 = 0
  · rw [affine_at a u hu,infinity,if_pos h] at eq
    contradiction
  rw [from_second a v h] at eq
  rw [affine_inj a hu (to_first a v hv h) eq]
  exact ⟨inv_ne_zero h,h⟩

theorem north_coord (u : Zone) (hu : u ∈ points WDisk a.reciprocalFamily)
    (h : u.2.1 = 0) : u = (u.1,0,0) := by
  change u.2.2^2 = a.reciprocalFamily u.1 u.2.1 at hu
  have e : u.2.2^2 = 0 := by simpa [h,reciprocalFamily] using hu
  exact Prod.ext rfl (Prod.ext h (by by_contra hz; exact pow_ne_zero 2 hz e))

theorem infinity_inj {u v : Zone} (hu : u ∈ points WDisk a.reciprocalFamily)
    (hv : v ∈ points WDisk a.reciprocalFamily)
    (eq : infinity a u = infinity a v) : u = v := by
  have base := congrArg (proj a) eq
  rw [infinity_proj,infinity_proj] at base
  by_cases h : u.2.1 = 0
  · have hv₀ : v.2.1 = 0 := by
      by_contra k
      rw [from_second a v k] at eq
      exact (overlap a _ (to_first a v hv k) u hu eq.symm).2 h
    calc
      u = (u.1,0,0) := north_coord a u hu h
      _ = (v.1,0,0) := by rw [base]
      _ = v := (north_coord a v hv hv₀).symm
  rw [from_second a u h] at eq
  have k := (overlap a _ (to_first a u hu h) v hv eq).2
  rw [from_second a v k] at eq
  have e := congrArg change (affine_inj a (to_first a u hu h) (to_first a v hv k) eq)
  rwa [change_twice _ h,change_twice _ k] at e

theorem covered (t : Total a) :
    t ∈ affine a '' points WDisk a.poly ∪ infinity a '' points WDisk a.reciprocalFamily := by
  cases t with
  | finite u => exact Or.inl ⟨u.val,u.property,affine_at _ _ _⟩
  | north z =>
    refine Or.inr ⟨(z,0,0),?_,by simp [infinity]⟩
    change (0:ℂ)^2 = a.reciprocalFamily z 0
    simp [reciprocalFamily]

#print axioms overlap
#print axioms infinity_inj
#print axioms covered
end
end Bolza.Geo.WideFamily
