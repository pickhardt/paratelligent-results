import Mathlib

/-! # Shifts and reversals of a closed curve
The map s ↦ ε s + c modulo L, for ε = ±1, as a measurable bijection of the line
which preserves Lebesgue measure on [0,L] and is trivial outside (0,L]. -/
namespace Klein.Turn
open MeasureTheory Set
noncomputable section
set_option Elab.async false
variable {L : ℝ} (hL : 0 < L) (ε c : ℝ)

def raw (s : ℝ) : ℝ := toIocMod hL 0 (ε*s+c)

theorem raw_mem (s : ℝ) : raw hL ε c s ∈ Ioc 0 L := by
  simpa [raw] using toIocMod_mem_Ioc hL 0 (ε*s+c)

/-- The representative differs from ε s + c by a multiple of L. -/
theorem raw_spec (s : ℝ) : ∃ n : ℤ, raw hL ε c s = ε*s+c+n*L :=
  ⟨-toIocDiv hL 0 (ε*s+c),by
    have h := toIocMod_add_toIocDiv_zsmul hL 0 (ε*s+c)
    rw [zsmul_eq_mul] at h
    rw [raw,Int.cast_neg]; linarith only [h]⟩

include hL in
theorem unique {x y : ℝ} (hx : x ∈ Ioc 0 L) (hy : y ∈ Ioc 0 L) {n : ℤ} (h : x = y+n*L) : x = y := by
  have a : (n:ℝ) < 1 := by
    by_contra! k
    have := mul_le_mul_of_nonneg_right k hL.le
    linarith [hx.2,hy.1]
  have b : (-1:ℝ) < n := by
    by_contra! k
    have := mul_le_mul_of_nonneg_right k hL.le
    linarith [hx.1,hy.2]
  have a' : n < 1 := by exact_mod_cast a
  have b' : -1 < n := by exact_mod_cast b
  have z : n = 0 := by omega
  rw [h,z]; simp

theorem back (hε : ε = 1 ∨ ε = -1) {s : ℝ} (hs : s ∈ Ioc 0 L) :
    raw hL ε (-(ε*c)) (raw hL ε c s) = s := by
  obtain ⟨n,hn⟩ := raw_spec hL ε c s
  obtain ⟨m,hm⟩ := raw_spec hL ε (-(ε*c)) (raw hL ε c s)
  rcases hε with rfl|rfl
  · apply unique hL (raw_mem ..) hs (n := n+m)
    rw [hm,hn]; push_cast; ring
  · apply unique hL (raw_mem ..) hs (n := m-n)
    rw [hm,hn]; push_cast; ring

theorem raw_measurable : Measurable (raw hL ε c) := by
  have e : raw hL ε c = fun s => (ε*s+c)-(⌈(ε*s+c)/L⌉-1:ℤ)*L := by
    funext s
    apply unique hL (raw_mem ..) (n := (⌈(ε*s+c)/L⌉-1)-toIocDiv hL 0 (ε*s+c))
    · have a := Int.ceil_lt_add_one ((ε*s+c)/L)
      have b := Int.le_ceil ((ε*s+c)/L)
      rw [div_le_iff₀ hL] at b
      have a' : ((⌈(ε*s+c)/L⌉:ℝ)-1)*L < ε*s+c := by
        rw [←lt_div_iff₀ hL]; linarith
      push_cast
      constructor <;> linarith
    · have h := toIocMod_add_toIocDiv_zsmul hL 0 (ε*s+c)
      rw [zsmul_eq_mul] at h
      rw [raw]; push_cast; linarith only [h]
  rw [e]
  have k : Measurable (fun s : ℝ => ε*s+c) := by fun_prop
  have m : Measurable (fun s : ℝ => (((⌈(ε*s+c)/L⌉-1:ℤ):ℤ):ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => ((n-1:ℤ):ℝ))).comp (Int.measurable_ceil.comp (k.div_const L))
  exact k.sub (m.mul_const L)

open Classical in
/-- The bijection of the line. -/
def turn (hε : ε = 1 ∨ ε = -1) : ℝ ≃ᵐ ℝ where
  toFun s := if s ∈ Ioc 0 L then raw hL ε c s else s
  invFun s := if s ∈ Ioc 0 L then raw hL ε (-(ε*c)) s else s
  left_inv s := by
    by_cases h : s ∈ Ioc 0 L
    · simp only [if_pos h,if_pos (raw_mem hL ε c s),back hL ε c hε h]
    · simp only [if_neg h]
  right_inv s := by
    by_cases h : s ∈ Ioc 0 L
    · have k := back hL ε (-(ε*c)) hε h
      have e : -(ε*(-(ε*c))) = c := by rcases hε with rfl|rfl <;> ring
      rw [e] at k
      simp only [if_pos h,if_pos (raw_mem hL ε (-(ε*c)) s),k]
    · simp only [if_neg h]
  measurable_toFun := (raw_measurable hL ε c).ite measurableSet_Ioc measurable_id
  measurable_invFun := (raw_measurable hL ε _).ite measurableSet_Ioc measurable_id

theorem turn_apply (hε : ε = 1 ∨ ε = -1) {s : ℝ} (hs : s ∈ Ioc 0 L) :
    turn hL ε c hε s = raw hL ε c s := if_pos hs

theorem turn_preserving (hε : ε = 1 ∨ ε = -1) :
    MeasurePreserving (turn hL ε c hε) (volume.restrict (Icc 0 L)) (volume.restrict (Icc 0 L)) := by
  haveI : Fact (0 < L) := ⟨hL⟩
  rw [←restrict_Ioc_eq_restrict_Icc]
  let ρ := volume.restrict (Ioc (0:ℝ) L)
  have p : MeasurePreserving (fun x : ℝ => (x : AddCircle L)) ρ volume := by
    simpa [ρ] using AddCircle.measurePreserving_mk L 0
  -- a function on the line whose class is the rigid motion of the circle
  have q : MeasurePreserving (fun x : AddCircle L => if ε = 1 then x+(c:AddCircle L) else -x+(c:AddCircle L))
      volume volume := by
    rcases hε with rfl|rfl
    · simpa using measurePreserving_add_right (volume : Measure (AddCircle L)) (c:AddCircle L)
    · have n : (-1:ℝ) ≠ 1 := by norm_num
      simp only [if_neg n]
      exact (measurePreserving_add_right volume (c:AddCircle L)).comp (Measure.measurePreserving_neg volume)
  let σ : AddCircle L → ℝ := fun x => (AddCircle.measurableEquivIoc L 0 x : ℝ)
  have mσ : Measurable σ := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L 0).measurable
  have memσ (x) : σ x ∈ Ioc 0 L := by simpa using (AddCircle.measurableEquivIoc L 0 x).2
  have sec (x : AddCircle L) : ((σ x : ℝ) : AddCircle L) = x :=
    (AddCircle.measurableEquivIoc L 0).symm_apply_apply x
  have lift {x y : ℝ} (hx : x ∈ Ioc 0 L) (hy : y ∈ Ioc 0 L) (h : (x:AddCircle L) = y) : x = y := by
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
    rw [zsmul_eq_mul] at hn
    exact unique hL hx hy (n := n) (by linarith only [hn])
  have r : MeasurePreserving σ volume ρ := by
    refine ⟨mσ,?_⟩
    rw [←p.map_eq,Measure.map_map mσ p.measurable]
    have e : (σ ∘ fun x : ℝ => (x : AddCircle L)) =ᵐ[ρ] id := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact lift (memσ _) hx (sec _)
    rw [Measure.map_congr e,Measure.map_id]
  have t := r.comp (q.comp p)
  refine ⟨(turn hL ε c hε).measurable,?_⟩
  refine (Measure.map_congr ?_).trans t.map_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [turn_apply hL ε c hε hs]
  apply lift (raw_mem ..) (memσ _)
  rw [Function.comp_apply,sec]
  obtain ⟨n,hn⟩ := raw_spec hL ε c s
  have z : (((n:ℝ)*L : ℝ) : AddCircle L) = 0 := by
    rw [←zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [hn,AddCircle.coe_add,z,add_zero,AddCircle.coe_add]
  rcases hε with rfl|rfl
  · simp
  · have n : (-1:ℝ) ≠ 1 := by norm_num
    simp [if_neg n]

#print axioms turn_preserving
end
end Klein.Turn
