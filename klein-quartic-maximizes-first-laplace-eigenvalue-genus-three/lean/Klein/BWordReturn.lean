import BWordAxis

/-! Any shift of a lifted closed geodesic has a nonzero power that is a
whole number of periods. We use only the displacement gap and a finite
partition of one traversal. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Frames
variable {d : ℝ}

theorem near (J : Frames a) {r s : ℝ} (eq : C.path i r = C.path i s)
    (small : ∀ k, |s-r| < l k) : r=s := by
  apply J.inject i
  by_contra ne
  have e := (a.coding.over i r).trans (eq.trans (a.coding.over i s).symm)
  obtain ⟨k,n,h,u⟩ := C.toCover.motion (a.coding.plane i r) (a.coding.plane i s) e ne
  rw [J.axis_lor,cosh_le_cosh,abs_sub_comm] at u
  have lo : l k ≤ (n:ℝ)*l k :=
    le_mul_of_one_le_left (C.positiveLength k).le (by exact_mod_cast h)
  exact (not_lt.mpr (lo.trans ((le_abs_self _).trans u))) (small k)

namespace Shift
theorem returns (u : J.Shift i g d) : ∃ (n : ℕ) (k : ℤ), 0 < n ∧ g^n = D.axis i ^ k := by
  obtain ⟨r,hr,lo⟩ := C.toFamily.shortest
  let p (n : ℕ) := toIcoMod (C.positiveLength i) 0 (n*d)
  have hp (n : ℕ) : p n ∈ Set.Ico 0 (l i) := toIcoMod_mem_Ico' (C.positiveLength i) _
  have eq (n : ℕ) : C.path i (p n) = C.path i 0 := by
    have e := (u.zpow (n:ℤ)).same 0
    rw [zero_add,Int.cast_natCast] at e
    exact ((C.primitive i).sub_zsmul_eq _).trans e
  let f (n : ℕ) := ⌊p n/r⌋₊
  have fm : Set.MapsTo f Set.univ (Set.Iic ⌊l i/r⌋₊) :=
    fun n _ => Nat.floor_mono (div_le_div_of_nonneg_right (hp n).2.le hr.le)
  obtain ⟨x,_,y,_,ne,h⟩ :=
    Set.infinite_univ.exists_ne_map_eq_of_mapsTo fm (Set.finite_Iic _)
  have e := J.near ((eq x).trans (eq y).symm)
    (fun k => lt_of_lt_of_le (Lifted.bin (hp x).1 (hp y).1 hr h) (lo k))
  have make (s t : ℕ) (lt : s < t) (q : p s = p t) :
      ∃ (n : ℕ) (k : ℤ), 0 < n ∧ g^n = D.axis i ^ k := by
    obtain ⟨k,z⟩ := (toIcoMod_eq_toIcoMod (C.positiveLength i)).mp q
    rw [zsmul_eq_mul,← sub_mul,← Nat.cast_sub lt.le] at z
    refine ⟨t-s,k,by omega,?_⟩
    have v := u.zpow ((t-s:ℕ):ℤ)
    rw [zpow_natCast,Int.cast_natCast,z] at v
    exact J.equal v ((J.axis i).zpow k)
  rcases lt_or_gt_of_ne ne with t|t
  · exact make x y t e
  · exact make y x t e.symm

#print axioms returns
end Shift
end Frames
end
end Klein.Pants.Weave.Paving

