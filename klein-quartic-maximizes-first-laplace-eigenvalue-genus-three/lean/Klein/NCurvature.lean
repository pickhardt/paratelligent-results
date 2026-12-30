import NLaws
import RModes

/-! # Bochner's formula for the eigenfunctions
The formula cited for the gradients of the eigenfunctions follows from the one proved for
vector fields, by polarization. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

theorem function_periodic (u : UpperUniformization) (f : KleinCurve → ℝ) : Periodic (diskRead u f) := fun k hk z hz =>
  (period u f z (k.atZ z) hz (k.maps hz) ⟨k,hk,rfl⟩).symm
theorem ball_regular {n : WithTop ℕ∞} {f : ℂ → ℝ} (h : ContDiffOn ℝ n f (ball (0:ℂ) 1)) : Regular n f := fun _ hz =>
  h.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

theorem integrable_cont {F : Faces → ℝ} (h : Continuous F) : Integrable F μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem hessian_symm {F : ℂ → ℝ} {z : ℂ} (d : ContDiffAt ℝ 2 F z) (i j : Bool) : rhessianAt F z i j = rhessianAt F z j i := by
  rw [rhessianAt,rhessianAt,partial_two d,partial_two d,second_symm d]
  cases i <;> cases j <;> simp [symbol]

variable {u : UpperUniformization} {g : ℝ} (m : Spectrum u g)

/-- The jet of the gradient of an eigenfunction. -/
def modeFlow (n : ℕ) (x : Faces) : Gauge.Flow := flowOf standardFrames (fderiv ℝ (diskRead u (m.f n))) x

theorem mode_jet (n : ℕ) (x : Faces) : let a := modeFlow m n x
    m.dOne n false x = a.x ∧ m.dOne n true x = a.y ∧ m.dTwo n false false x = a.xx ∧ m.dTwo n false true x = a.xy ∧
      m.dTwo n true false x = a.yx ∧ m.dTwo n true true x = a.yy := by
  have r := ball_regular (m.smooth n)
  obtain ⟨h1,h2,h3,h4,h5⟩ := chart_jet standardFrames r (P:=fun i => diskRead u (m.f n) ∘ place i) (fun _ _ _ => rfl) x
  have dF : ContDiffAt ℝ 2 (diskRead u (m.f n) ∘ place x.1) x.2.val := (r _ (place_mem x)).comp _ (place_smooth x.1 x.2.property.1)
  refine ⟨h1,h2,h3,h4,?_,h5⟩
  exact (hessian_symm dF true false).trans (h4.trans (flow_symm standardFrames r x))

theorem mode_trace (n : ℕ) (x : Faces) : (modeFlow m n x).xx+(modeFlow m n x).yy = -m.scalar.eigen n*value (diskRead u (m.f n)) x := by
  obtain ⟨_,_,h3,_,_,h5⟩ := mode_jet m n x
  have a := lapAt_trace (diskRead u (m.f n) ∘ place x.1) x.2.val
  rw [m.equation n x.1 _ x.2.property] at a
  rw [←h3,←h5]
  change rhessianAt (diskRead u (m.f n) ∘ place x.1) x.2.val false false+rhessianAt (diskRead u (m.f n) ∘ place x.1) x.2.val true true = _
  unfold value; linarith only [a]

/-- Bochner's formula for the gradients of eigenfunctions. -/
theorem gradient_law (gauss : ChamberGauss) (third : ∀ n, ContDiffOn ℝ 3 (diskRead u (m.f n)) (ball (0:ℂ) 1)) : m.GradientLaw := by
  intro n k
  let F := standardFrames
  let V := fun n => fderiv ℝ (diskRead u (m.f n))
  have r (n : ℕ) := ball_regular (m.smooth n)
  have p (n : ℕ) := function_periodic u (m.f n)
  have iV (n : ℕ) : Invariant (V n) := (p n).grad (r n).weaken
  have dV (n : ℕ) : Smooth 2 (V n) := fun z hz => (ball_regular (third n) z hz).fderiv_right (m:=2) (by rw [two_add_one_eq_three])
  have c (n : ℕ) (i : Fin 6) : Continuous fun x => pack (modeFlow m n x) i := comp_cont F (dV n).weaken i
  have cv (n : ℕ) := value_cont (r n).weaken
  have b0 := bochner_integral F gauss ((iV n).add (iV k)) ((dV n).add (dV k))
  have b1 := bochner_integral F gauss (iV n) (dV n)
  have b2 := bochner_integral F gauss (iV k) (dV k)
  have cd (n : ℕ) : Continuous fun x => defectOf (flowOf F (V n) x) := by
    have := (((((c n 2).add (c n 5)).pow 2).add (((c n 3).sub (c n 4)).pow 2)).add ((continuous_const (y:=(2:ℝ))).mul (((c n 0).pow 2).add ((c n 1).pow 2)))).sub
      (((((((c n 0).pow 2).add ((c n 1).pow 2)).add ((c n 2).pow 2)).add ((c n 3).pow 2)).add ((c n 4).pow 2)).add ((c n 5).pow 2))
    exact this
  have cH : Continuous (m.hessPair n k) := by
    have := (((c n 2).mul (c k 2)).add ((c n 3).mul (c k 3))).add (((c n 4).mul (c k 4)).add ((c n 5).mul (c k 5)))
    refine this.congr fun x => ?_
    obtain ⟨_,_,a3,a4,a5,a6⟩ := mode_jet m n x
    obtain ⟨_,_,b3,b4,b5,b6⟩ := mode_jet m k x
    rw [Spectrum.hessPair,a3,a4,a5,a6,b3,b4,b5,b6]; rfl
  have cG : Continuous (m.dfPair n k) := by
    have := ((c n 0).mul (c k 0)).add ((c n 1).mul (c k 1))
    refine this.congr fun x => ?_
    obtain ⟨a1,a2,_⟩ := mode_jet m n x
    obtain ⟨b1,b2,_⟩ := mode_jet m k x
    rw [Spectrum.dfPair,a1,a2,b1,b2]; rfl
  have cP : Continuous fun x => value (diskRead u (m.f n)) x*value (diskRead u (m.f k)) x := (cv n).mul (cv k)
  have point (x : Faces) : defectOf (flowOf F (fun z => V n z+V k z) x) = (defectOf (flowOf F (V n) x)+defectOf (flowOf F (V k) x))+
      2*(m.scalar.eigen n*m.scalar.eigen k*(value (diskRead u (m.f n)) x*value (diskRead u (m.f k)) x)+(m.dfPair n k x-m.hessPair n k x)) := by
    have e := pack_add F (dV n).weaken (dV k).weaken x
    have q (i : Fin 6) := congrFun e i
    have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5
    simp [pack] at q0 q1 q2 q3 q4 q5
    obtain ⟨a1,a2,a3,a4,a5,a6⟩ := mode_jet m n x
    obtain ⟨b1,b2,b3,b4,b5,b6⟩ := mode_jet m k x
    have t1 := mode_trace m n x
    have t2 := mode_trace m k x
    have s1 := flow_symm F (r n) x
    have s2 := flow_symm F (r k) x
    rw [Spectrum.dfPair,Spectrum.hessPair,a1,a2,a3,a4,a5,a6,b1,b2,b3,b4,b5,b6]
    have tt : m.scalar.eigen n*m.scalar.eigen k*(value (diskRead u (m.f n)) x*value (diskRead u (m.f k)) x) =
        ((modeFlow m n x).xx+(modeFlow m n x).yy)*((modeFlow m k x).xx+(modeFlow m k x).yy) := by rw [t1,t2]; ring
    rw [tt]
    simp only [defectOf,q0,q1,q2,q3,q4,q5]
    simp only [modeFlow,F,V] at *
    rw [s1,s2]; ring
  rw [integral_congr_ae (.of_forall point),integral_add ((integrable_cont (cd n)).add'' (integrable_cont (cd k)))
      ((((integrable_cont cP).const_mul _).add'' ((integrable_cont cG).sub' (integrable_cont cH))).const_mul 2),
    integral_add (integrable_cont (cd n)) (integrable_cont (cd k)),b1,b2,integral_const_mul,
    integral_add ((integrable_cont cP).const_mul _) ((integrable_cont cG).sub' (integrable_cont cH)),integral_const_mul,
    integral_sub (integrable_cont cG) (integrable_cont cH)] at b0
  have green := stokes_product F gauss (p n) (r n).weaken (iV k) (dV k).weaken
  have gr : (∫ x, m.dfPair n k x ∂μ) = m.scalar.eigen k*∫ x, value (diskRead u (m.f n)) x*value (diskRead u (m.f k)) x ∂μ := by
    have e (x : Faces) : value (diskRead u (m.f n)) x*((flowOf F (V k) x).xx+(flowOf F (V k) x).yy)+
        ((flowOf F (V n) x).x*(flowOf F (V k) x).x+(flowOf F (V n) x).y*(flowOf F (V k) x).y) =
        m.dfPair n k x-m.scalar.eigen k*(value (diskRead u (m.f n)) x*value (diskRead u (m.f k)) x) := by
      obtain ⟨a1,a2,_⟩ := mode_jet m n x
      obtain ⟨b1,b2,_⟩ := mode_jet m k x
      have t2 : (flowOf F (V k) x).xx+(flowOf F (V k) x).yy = _ := mode_trace m k x
      rw [Spectrum.dfPair,a1,a2,b1,b2,t2]
      change _+((modeFlow m n x).x*(modeFlow m k x).x+(modeFlow m n x).y*(modeFlow m k x).y) = _
      ring
    rw [integral_congr_ae (.of_forall e),integral_sub (integrable_cont cG) ((integrable_cont cP).const_mul _),integral_const_mul] at green
    linarith only [green]
  rw [gr] at b0 ⊢
  linarith only [b0]

#print axioms gradient_law
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
