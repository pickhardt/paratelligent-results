import WWeights
import WCodes
import WCore

/-! # The scalar and gradient instances of the divergence identity

All densities, tensor entries, and divergence terms are constructed
on the chamber spaces. Only the integrated Gauss identities and the
boundary norm identities are arguments. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

section
variable {S : Type} [MeasurableSpace S] {m : Measure S} {f g w : S → ℝ} {u v : ℝ}

private theorem addData (h : normData m f u) (k : normData m g v) :
    normData m (fun x => f x + g x) (u+v) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1,h.2,k.2]⟩

private theorem addWeights (h : normData m (fun x => w x * f x) u)
    (k : normData m (fun x => w x * g x) v) :
    normData m (fun x => w x * (f x + g x)) (u+v) := by
  simp only [mul_add]
  exact addData h k

end

private theorem divData (f : Bulk) :
    normData μ (fun p => (2*cosh (pole.r p))^2 * (f p)^2) (‖Cmul f‖^2) := by
  refine ⟨(normL2 (Cmul f)).1.congr ?_,(weighted_norms f).1.symm⟩
  filter_upwards [cmul_ae f] with p e
  rw [e,mul_pow]

private theorem vecData (f : Bulk) :
    normData μ (fun p => sinh (pole.r p)^2 * (f p)^2) (‖Xmul f‖^2+‖Ymul f‖^2) := by
  refine ⟨(addData (normL2 (Xmul f)) (normL2 (Ymul f))).1.congr ?_,(weighted_norms f).2.symm⟩
  filter_upwards [xmul_ae f,ymul_ae f] with p e h
  rw [e,h,mul_pow,mul_pow,←add_mul,Radial.radial_length]

private theorem traceData (f : EdgeL) :
    normData ν (fun p => sinh (pole.d p)*(f p)^2) ⟪f,Dmul f⟫ :=
  weighted_edge f

private theorem bankData (l r : EdgeL) :
    normData ν (fun p => sinh (pole.d p) * ((l p)^2+(r p)^2)) (⟪l,Dmul l⟫+⟪r,Dmul r⟫) :=
  addWeights (w:=fun p => sinh (pole.d p)) (f:=fun p => (l p)^2) (g:=fun p => (r p)^2)
    (traceData l) (traceData r)

private theorem bothData (l r lt rt : EdgeL) :
    normData ν (fun p => sinh (pole.d p) * (((l p)^2+(r p)^2)+((lt p)^2+(rt p)^2)))
      ((⟪l,Dmul l⟫+⟪r,Dmul r⟫)+(⟪lt,Dmul lt⟫+⟪rt,Dmul rt⟫)) :=
  addWeights (w:=fun p => sinh (pole.d p)) (f:=fun p => (l p)^2+(r p)^2)
    (g:=fun p => (lt p)^2+(rt p)^2) (bankData l r) (bankData lt rt)

variable (b : HilbertBasis ℕ ℝ Bulk)

def scalarDiv (f fx fy p : Bulk) (l r : EdgeL)
    (he : ‖p‖^2 = ‖l‖^2 + ‖r‖^2)
    (hg : ⟪l,Dmul l⟫ + ⟪r,Dmul r⟫ = ⟪f,Cmul f⟫ + 2*(⟪fx,Xmul f⟫ + ⟪fy,Ymul f⟫)) :
    Divergence μ ν pole f (couple b fx fy) p where
  div := Cmul f
  tensor := couple b (Xmul f) (Ymul f)
  A x := (f x)^2
  Bdy x := (l x)^2 + (r x)^2
  A0 := Filter.Eventually.of_forall fun _ => sq_nonneg _
  B0 := Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  iA := (normL2 f).1
  iB := (addData (normL2 l) (normL2 r)).1
  L2 := (normL2 f).2.symm
  edge := he.trans (addData (normL2 l) (normL2 r)).2.symm
  divL2 := (weighted_norms f).1
  tensorL2 := (couple_norm _ _ _).trans (weighted_norms f).2
  traceInt := (bankData l r).1
  gauss := by rw [couple_inner]; exact (bankData l r).2.trans hg

def gradDiv (fx fy xx xy yx yy q : Bulk) (l r lt rt : EdgeL)
    (he : ‖q‖^2 = (‖l‖^2 + ‖r‖^2) + (‖lt‖^2 + ‖rt‖^2))
    (hg : (⟪l,Dmul l⟫ + ⟪r,Dmul r⟫)+(⟪lt,Dmul lt⟫+⟪rt,Dmul rt⟫) =
      (⟪fx,Cmul fx⟫+⟪fy,Cmul fy⟫)+2*((⟪xx,Xmul fx⟫+⟪xy,Ymul fx⟫)+
        (⟪yx,Xmul fy⟫+⟪yy,Ymul fy⟫))) :
    Divergence μ ν pole (couple b fx fy) (couple b (couple b xx xy) (couple b yx yy)) q where
  div := couple b (Cmul fx) (Cmul fy)
  tensor := couple b (couple b (Xmul fx) (Ymul fx)) (couple b (Xmul fy) (Ymul fy))
  A x := (fx x)^2 + (fy x)^2
  Bdy x := ((l x)^2 + (r x)^2) + ((lt x)^2 + (rt x)^2)
  A0 := Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  B0 := Filter.Eventually.of_forall fun _ =>
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  iA := (addData (normL2 fx) (normL2 fy)).1
  iB := (addData (addData (normL2 l) (normL2 r)) (addData (normL2 lt) (normL2 rt))).1
  L2 := (couple_norm _ _ _).trans (addData (normL2 fx) (normL2 fy)).2.symm
  edge := he.trans
    (addData (addData (normL2 l) (normL2 r)) (addData (normL2 lt) (normL2 rt))).2.symm
  divL2 := (couple_norm _ _ _).trans
    (addWeights (w:=fun p => (2*cosh (pole.r p))^2) (f:=fun p => (fx p)^2)
      (g:=fun p => (fy p)^2) (divData fx) (divData fy)).2.symm
  tensorL2 := by
    simp only [couple_norm]
    exact (addWeights (w:=fun p => sinh (pole.r p)^2) (f:=fun p => (fx p)^2)
      (g:=fun p => (fy p)^2) (vecData fx) (vecData fy)).2.symm
  traceInt := (bothData l r lt rt).1
  gauss := by
    simp only [couple_inner]
    exact (bothData l r lt rt).2.trans hg

#print axioms scalarDiv
#print axioms gradDiv
end
end Klein.Stability.Tiles.Triangulation.Standard
