import YEnergy

/-! # The weak vector jet and its tensor coefficient
The six coordinates record the two vector components followed by the two
rows of the covariant derivative. The trace, the alternating part and the
trace-free symmetric part give an orthogonal decomposition of the latter. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric ComplexColumn
variable {u : UpperUniformization} {g : ℝ}

namespace WeakJet

abbrev Pack := EuclideanSpace ℝ (Fin 6)
abbrev Space := Lp Pack 2 μ

def read (w : Space) (x : Faces) : Gauge.Flow :=
  ⟨w x 0,w x 1,w x 2,w x 3,w x 4,w x 5⟩

private def coord (i : Fin 6) : Pack →L[ℝ] ℝ := EuclideanSpace.proj i

private def strainL : Pack →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => ⟨(p 2 - p 5)/2, (p 3 + p 4)/2⟩
    map_add' := by
      intro u v
      apply Complex.ext <;> simp <;> ring
    map_smul' := by
      intro t u
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring }

def X : Space →L[ℝ] Bulk := (coord 0).compLpL 2 μ
def Y : Space →L[ℝ] Bulk := (coord 1).compLpL 2 μ
def div : Space →L[ℝ] Bulk := (coord 2 + coord 5).compLpL 2 μ
def curl : Space →L[ℝ] Bulk := (coord 3 - coord 4).compLpL 2 μ
def D : Space →L[ℝ] TensorL := strainL.compLpL 2 μ

theorem X_ae (w : Space) : X w =ᵐ[μ] fun x => (read w x).x :=
  (coord 0).coeFn_compLpL w

theorem Y_ae (w : Space) : Y w =ᵐ[μ] fun x => (read w x).y :=
  (coord 1).coeFn_compLpL w

theorem div_ae (w : Space) : div w =ᵐ[μ] fun x => (read w x).xx + (read w x).yy :=
  (coord 2 + coord 5).coeFn_compLpL w

theorem curl_ae (w : Space) : curl w =ᵐ[μ] fun x => (read w x).xy - (read w x).yx :=
  (coord 3 - coord 4).coeFn_compLpL w

theorem D_ae (w : Space) : D w =ᵐ[μ] fun x => Gauge.strain (read w x) :=
  strainL.coeFn_compLpL w

private theorem pointwise (v w : Space) (x : Faces) :
    4 * ⟪Gauge.strain (read v x), Gauge.strain (read w x)⟫ =
    2 * ⟪v x,w x⟫ - 2 * (⟪(read v x).x,(read w x).x⟫ + ⟪(read v x).y,(read w x).y⟫) -
      ⟪(read v x).xx + (read v x).yy,(read w x).xx + (read w x).yy⟫ -
      ⟪(read v x).xy - (read v x).yx,(read w x).xy - (read w x).yx⟫ := by
  have c (u z : ℂ) : ⟪u,z⟫ = z.re*u.re + z.im*u.im := by
    change (z * conj u).re = _
    simp
  rw [c,PiLp.inner_apply]
  simp [read,Gauge.strain,Fin.sum_univ_succ]
  ring

theorem polarization (v w : Space) :
    4 * ⟪D v,D w⟫ = 2 * ⟪v,w⟫ - 2 * (⟪X v,X w⟫ + ⟪Y v,Y w⟫) -
      ⟪div v,div w⟫ - ⟪curl v,curl w⟫ := by
  have a := (L2.integrable_inner (𝕜:=ℝ) v w).const_mul (2:ℝ)
  have b := L2.integrable_inner (𝕜:=ℝ) (X v) (X w)
  have c := L2.integrable_inner (𝕜:=ℝ) (Y v) (Y w)
  have d := L2.integrable_inner (𝕜:=ℝ) (div v) (div w)
  have f := L2.integrable_inner (𝕜:=ℝ) (curl v) (curl w)
  have e := (b.add'' c).const_mul (2:ℝ)
  simp only [L2.inner_def]
  rw [← integral_add b c, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub a e, ← integral_sub (a.sub' e) d, ← integral_sub ((a.sub' e).sub' d) f]
  apply integral_congr_ae
  filter_upwards [X_ae v,X_ae w,Y_ae v,Y_ae w,div_ae v,div_ae w,curl_ae v,curl_ae w,
    D_ae v,D_ae w] with x xv xw yv yw dv dw cv cw av aw
  rw [xv,xw,yv,yw,dv,dw,cv,cw,av,aw]
  exact pointwise v w x

#print axioms polarization
end WeakJet
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
