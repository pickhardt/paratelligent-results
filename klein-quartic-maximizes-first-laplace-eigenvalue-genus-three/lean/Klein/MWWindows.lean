import MWGrid
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

variable {ell a b c : ℝ}

theorem phase_read {l : ℝ} (hl : 0 < l) (j : Fin 8) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    Fermi.t l j y ∈ Ico (0:ℝ) l ∧ segmentID l (Fermi.t l j y) = j ∧ along l (Fermi.t l j y) = y := by
  have p : Fermi.t l j y ∈ Ico (0:ℝ) l := by
    refine ⟨(segment hl j hy).1,?_⟩
    have z : (j.val:ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have v := mul_lt_mul_of_pos_left (show (j.val:ℝ)+y < 8 by linarith only [z,hy.2])
      (show 0 < l/8 by positivity)
    unfold Fermi.t;linarith only [v]
  have h := phase hl p
  exact ⟨p,arc hl h.1 hy h.2⟩

def tube (he : 3.92932 < ell) (ha : a/2 ∈ box) : Grid ell ℕ (Bool × Fin 8) where
  domain := band ×ˢ Ico (0:ℝ) a
  chart p := Fermi.plane p.1 p.2
  cells := range 15
  tag p := ix p.1
  side p := (minus p.1,segmentID a p.2)
  pt p := (frac p.1,along a p.2)
  unpack k j p := (coord j.1 k p.1, Fermi.t a j.2 p.2)
  patch k h j := Fermi.patch j.1 j.2 ha he h
  price _ _ _ _ := rfl
  valid p hp := by
    have h := cell hp.1
    have z := phase (show 0 < a by linarith only [ha.1]) hp.2
    exact ⟨h.1,⟨h.2.1,z.1⟩,Prod.ext h.2.2 z.2⟩
  read k hk j p hp := by
    have h := Window.read (r:=j.1) hk hp.1
    have z := phase_read (show 0 < a by linarith only [ha.1]) j.2 hp.2
    exact ⟨⟨extent _ hk hp.1,z.1⟩,h.1,Prod.ext h.2.1 z.2.1,Prod.ext h.2.2 z.2.2⟩

def squareGrid (w : Crossing a b c) (he : 3.92932 < ell) (h : Face.supp a b c) :
    Grid ell (ℕ × ℕ) (Bool × Bool) where
  domain := band ×ˢ band
  chart p := spatial w p.1 p.2
  cells := range 15 ×ˢ range 15
  tag p := (ix p.1,ix p.2)
  side p := (minus p.1,minus p.2)
  pt p := (frac p.1,frac p.2)
  unpack k j p := (coord j.1 k.1 p.1,coord j.2 k.2 p.2)
  patch k _ j := Face.patch w k j.1 j.2 h he
  price _ _ _ _ := rfl
  valid p hp := by
    have u := cell hp.1
    have v := cell hp.2
    exact ⟨Finset.mem_product.mpr ⟨u.1,v.1⟩,⟨u.2.1,v.2.1⟩,Prod.ext u.2.2 v.2.2⟩
  read k hk j p hp := by
    obtain ⟨l,r⟩ := Finset.mem_product.mp hk
    have u := Window.read (r:=j.1) l hp.1
    have v := Window.read (r:=j.2) r hp.2
    exact ⟨⟨extent _ l hp.1,extent _ r hp.2⟩,Prod.ext u.1 v.1,
      Prod.ext u.2.1 v.2.1,Prod.ext u.2.2 v.2.2⟩

#print axioms tube
#print axioms squareGrid

end Window
end
end Klein.Spline.Deck.Patches
