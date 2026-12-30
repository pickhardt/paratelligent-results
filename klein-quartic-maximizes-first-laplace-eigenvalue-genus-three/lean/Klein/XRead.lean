import XAgree
import XStress
import XPack
/-! # Reading the fixed chambers
A signed first trace is divided by the conformal factor for the disk
coordinate. The factor is strictly positive along each closed arc. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

open Finset
variable (c : Coding) (w : ColumnSpace Bulk)

def readCut : Gallery.Readout := fun b n i y =>
  if h : b < 36 then framed c n (port ⟨b,h⟩).2 w (onPort ⟨b,h⟩ y)
      ⟨i%8,Nat.mod_lt _ (by decide)⟩ / (Glass.gauge b y : ℂ)
  else 0

theorem gauge_nz (b : ℕ) {y : ℝ} (h : y ∈ Atlas.interval) : (Glass.gauge b y : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold Glass.gauge
  linarith only [(Atlas.conformal (Glass.wallAt b) y (abs_le.mpr h)).1]

theorem readCut_mul (b : Fin 36) (n : Bool) (i : Fin 8) {y : ℝ} (h : y ∈ Atlas.interval) :
    framed c n (port b).2 w (onPort b y) i = (Glass.gauge b y : ℂ) * readCut c w b n i y := by
  have m : (⟨i.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [readCut,dif_pos b.isLt,m,mul_div_cancel₀ _ (gauge_nz b h)]

theorem represents : Represents (whole c w) (readCut c w) := by
  intro b n i
  have a := port_ae (fun r p => whole c w n i r p = framed c n r w p i)
    (entry_ae c w n i) b
  filter_upwards [a,ae_restrict_mem (show MeasurableSet Atlas.interval from measurableSet_Icc)]
    with y hy h using hy.trans (readCut_mul c w b n i h)

theorem reads {P : Field} (d : SmoothChart c w P) (t : ChartSmooth P) : Reads (readCut c w) P := by
  intro b hb n i hi y hy
  apply mul_left_cancel₀ (gauge_nz b hy)
  exact (readCut_mul c w ⟨b,mem_range.mp hb⟩ n ⟨i,hi⟩ hy).symm.trans
    (agrees d t ⟨b,mem_range.mp hb⟩ n ⟨i,hi⟩ hy)

theorem represents_chart {P : Field} (d : SmoothChart c w P) (t : ChartSmooth P) :
    Represents (whole c w) (chartRead P) := by
  intro b n i
  filter_upwards [represents c w b n i,
    ae_restrict_mem (show MeasurableSet Atlas.interval from measurableSet_Icc)] with y e h
  rw [e,reads c w d t b (mem_range.mpr b.isLt) n i i.isLt y h]

#print axioms represents
#print axioms reads
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
