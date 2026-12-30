import ADrawCover
import ADrawRoute
import LCFrame

/-! Two based translates of a cuff pass through the same point of
a lifted transverse geodesic. Recover their relative power from the
actual parameters on the cuff. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

def laps (C : Cycles l) (i : ℕ) (s : ℝ) : ℤ := toIcoDiv (C.positiveLength i) 0 s

theorem residue {i j : ℕ} (h : C.surface.meet i j = 1)
    {r s : ℝ} (e : C.path i r = C.path j s) :
    s = (C.cross i j).2 + (laps C j s : ℝ) * l j := by
  have hi := C.positiveLength i
  have hj := C.positiveLength j
  have v : (toIcoMod hi 0 r, toIcoMod hj 0 s) ∈ C.toFamily.pairs i j := by
    apply C.toFamily.mem.mpr
    refine ⟨(C.center h).1, toIcoMod_mem_Ico' hi r, toIcoMod_mem_Ico' hj s, ?_⟩
    exact ((C.primitive i).sub_zsmul_eq _).trans (e.trans ((C.primitive j).sub_zsmul_eq _).symm)
  have w := C.toFamily.mem.mpr (C.center h)
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp ((C.card i j).symm.trans h)
  rw [hx,Finset.mem_singleton] at v w
  rw [w,←v]
  exact (by simpa only [laps,zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hj 0 s).symm)

theorem sheet_laps (z : Coding D) (i : ℕ) (s : ℝ) (k : ℤ) :
    z.sheet i (s + (k:ℝ)*l i) = D.axis i ^ k * z.sheet i s := by
  induction k using Int.induction_on with
  | hz => simp
  | hp k ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,←add_assoc,z.period,ih,
      add_comm (k:ℤ) 1,zpow_add,zpow_one,mul_assoc]
  | hn k ih =>
    have e := z.period i (s + (((-(k:ℤ)-1):ℤ):ℝ)*l i)
    rw [show s + (((-(k:ℤ)-1):ℤ):ℝ)*l i + l i = s + ((-(k:ℤ):ℤ):ℝ)*l i by push_cast;ring,
      ih] at e
    rw [show (-(k:ℤ)-1) = -1 + -(k:ℤ) by omega,zpow_add,zpow_neg_one,mul_assoc]
    rw [← show (-(k:ℤ)-1) = -1 + -(k:ℤ) by omega]
    exact (eq_inv_mul_iff_mul_eq.mpr e.symm)

def onLift (a : Anchored D) (i : ℕ) (r : ℝ) (g : D.Γ) (j : ℕ) (s : ℝ) : Prop :=
  C.act a.origin (a.identify g) (a.coding.lifted j s) = a.coding.lifted i r

theorem onLift.sheet {i j : ℕ} {r s : ℝ} {g : D.Γ}
    (u : onLift a i r g j s) (v : C.path i r = C.path j s) :
    g * a.coding.sheet j s = a.coding.sheet i r := by
  apply a.coding.identify.injective
  apply a.coding.free _ (a.coding.normalized (C.path i r))
  dsimp only
  rw [a.coding.compose, a.coding.atPoint i r,v,a.coding.atPoint j s]
  exact u

theorem change {i j : ℕ} {r s t : ℝ} {g h : D.Γ}
    (one : C.surface.meet i j = 1)
    (v : C.path i r = C.path j s) (w : C.path i r = C.path j t)
    (u : onLift a i r g j s) (z : onLift a i r h j t) :
    h = g * D.axis j ^ (laps C j s - laps C j t) := by
  have A := u.sheet v
  have B := z.sheet w
  rw [residue one v,sheet_laps,←mul_assoc] at A
  rw [residue one w,sheet_laps,←mul_assoc] at B
  have k := mul_right_cancel (A.trans B.symm)
  apply mul_right_cancel (b := D.axis j ^ laps C j t)
  rw [mul_assoc,←zpow_add,sub_add_cancel]
  exact k.symm

#print axioms change
end Joint
end
end Klein.Pants.Weave.Paving
