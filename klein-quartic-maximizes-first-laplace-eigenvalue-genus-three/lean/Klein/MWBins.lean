import LShared
/-! Half-open period windows give one longitudinal representative.
A radial cell at a knot may use either endpoint. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

def band := Set.Icc (-2.5 : ℝ) 2.5
def unit := Set.Icc (0:ℝ) 1

theorem split {x : ℝ} (n : ℕ) (hn : 0 < n) (hx : 0 ≤ x) (hu : x ≤ n) :
    ∃ i : Fin n, ∃ t ∈ unit, (i.val:ℝ) + t = x := by
  rcases hu.eq_or_lt with eq | lt
  · have h : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    exact ⟨⟨n-1,by omega⟩,1,⟨by norm_num,le_rfl⟩,h.trans eq.symm⟩
  · have l := Nat.floor_le hx
    have r := Nat.lt_floor_add_one x
    have k : ⌊x⌋₊ < n := by exact_mod_cast lt_of_le_of_lt l lt
    exact ⟨⟨_,k⟩,x-⌊x⌋₊,⟨sub_nonneg.mpr l,by linarith⟩,by simp⟩

def ix (x : ℝ) := min ⌊6*|x|⌋₊ 14
def frac (x : ℝ) := 6*|x|-ix x
def minus (x : ℝ) := decide (x < 0)

theorem cell {x : ℝ} (h : x ∈ band) :
    ix x ∈ range 15 ∧ frac x ∈ unit ∧ coord (minus x) (ix x) (frac x) = x := by
  have q : |x| ≤ 2.5 := abs_le.mpr h
  have r := Nat.lt_floor_add_one (6*|x|)
  have p := Nat.floor_le (show 0 ≤ 6*|x| by positivity)
  have v : (ix x:ℝ) ≤ 6*|x| := le_trans (Nat.cast_le.mpr (min_le_left _ _)) p
  have u : 6*|x| ≤ (ix x:ℝ)+1 := by
    unfold ix
    rw [Nat.cast_min]
    rcases le_total ((⌊6*|x|⌋₊:ℕ):ℝ) (↑(14:ℕ):ℝ) with le | le
    · rw [min_eq_left le];exact r.le
    · rw [min_eq_right le];norm_num;linarith
  refine ⟨mem_range.mpr (lt_of_le_of_lt (min_le_right _ _) (by decide)),
    ⟨sub_nonneg.mpr v,by unfold frac;linarith⟩,?_⟩
  by_cases e : x < 0
  · simp [coord,minus,e,sign,Axis.dist,frac,abs_of_neg e]
    ring
  · simp [coord,minus,e,sign,Axis.dist,frac,abs_of_nonneg (le_of_not_gt e)]

def eval (f : Field) (x : ℝ) := f (ix x) (frac x)
theorem even (f : Field) (x : ℝ) : eval f (-x) = eval f x := by
  simp [eval,ix,frac]

theorem read {r : Bool} {i : ℕ} {x : ℝ} (hi : i ∈ range 15)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ix (coord r i x) = i ∧ minus (coord r i x) = r ∧ frac (coord r i x) = x := by
  have z := cell (extent r hi hx)
  exact decode z.2.1 hx z.2.2

theorem pieces {l y : ℝ} (hl : 0 < l) (h : y ∈ Set.Ico (0:ℝ) l) :
    ∃ j : Fin 8, ∃ t ∈ unit, Fermi.t l j t = y := by
  have u : 8*y/l ≤ ((8:ℕ):ℝ) := by
    rw [div_le_iff₀ hl];norm_num;linarith only [h.2]
  obtain ⟨i,t,p,e⟩ := split 8 (by decide) (div_nonneg (mul_nonneg (by norm_num) h.1) hl.le) u
  exact ⟨i,t,p,by unfold Fermi.t;rw [e];field_simp;ring⟩

def segmentID (l y : ℝ) : Fin 8 :=
  if h : 0 < l ∧ y ∈ Set.Ico (0:ℝ) l then (pieces h.1 h.2).choose else 0
def along (l y : ℝ) : ℝ := 8*y/l - (segmentID l y).val

theorem phase {l y : ℝ} (hl : 0 < l) (h : y ∈ Set.Ico (0:ℝ) l) :
    along l y ∈ unit ∧ Fermi.t l (segmentID l y) (along l y) = y := by
  obtain ⟨t,ht,e⟩ := (pieces hl h).choose_spec
  have k : segmentID l y = (pieces hl h).choose := dif_pos ⟨hl,h⟩
  rw [show along l y = t by
    unfold along;rw [k];unfold Fermi.t at e;field_simp;linarith,k]
  exact ⟨ht,e⟩

#print axioms cell
#print axioms phase

end Window
end
end Klein.Spline.Deck.Patches
