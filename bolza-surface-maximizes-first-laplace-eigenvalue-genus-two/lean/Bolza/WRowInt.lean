import WTrace
import EighteenLinked
import WAux

/-! # Integrability of the five row terms

The normalized directions are finite linear combinations of bounded
fields. The two gradients are square integrable, so each mixed term is
integrable by Hölder's inequality. -/
namespace Bolza
open MeasureTheory Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

namespace Correct
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {m n a b : X → ℂ}

structure RowInt (μ : Measure X) (m n a b : X → ℂ) : Prop where
  ia : Integrable (fun x => ‖a x‖^2) μ
  ib : Integrable (fun x => ‖b x‖^2) μ
  iw : Integrable (fun x => weight (m x) (n x) (a x)) μ
  iv : Integrable (fun x => V (m x) (a x) (a x)+V (n x) (a x) (a x)) μ
  ic : Integrable (fun x => V (m x) (a x) (b x)-V (n x) (a x) (b x)) μ

theorem star_mem {r : ENNReal} (ha : MemLp a r μ) :
    MemLp (fun x => star (a x)) r μ := by
  apply ha.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable ha.1)
  exact ae_of_all _ fun _ => (norm_star _).le

theorem V_int (hm : MemLp m ⊤ μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => V (m x) (a x) (b x)) μ := by
  have k : MemLp (fun x => star (m x) * a x) 2 μ := ha.mul' (star_mem hm)
  exact (k.integrable_mul hb).re.const_mul (-2)

theorem row_int (hm : MemLp m ⊤ μ) (hn : MemLp n ⊤ μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) : RowInt μ m n a b := by
  have h (u : X → ℂ) (hu : MemLp u ⊤ μ) :
      MemLp (fun x => ‖u x‖^2) ⊤ μ := by
    simp only [sq]
    exact hu.norm.mul' hu.norm
  have h₀ : MemLp (fun x => (‖m x‖^2 + ‖n x‖^2)/2) ⊤ μ := by
    simp only [div_eq_inv_mul]
    exact ((h m hm).add (h n hn)).const_mul _
  have h₁ : MemLp (fun x => (‖m x‖^2 + ‖n x‖^2)/2*‖a x‖) 2 μ := ha.norm.mul' h₀
  refine ⟨ha.norm.integrable_sq, hb.norm.integrable_sq, ?_,
    (V_int hm ha ha).add (V_int hn ha ha),(V_int hm ha hb).sub (V_int hn ha hb)⟩
  simp only [weight,sq (‖a _‖),← mul_assoc]
  exact h₁.integrable_mul ha.norm

theorem Ortho.row_mem {d : ℝ} {f : Ortho μ d} (hu : MemLp f.u 2 μ)
    (hv : MemLp f.v 2 μ) (i j k : ℝ) (l : Fin 3) :
    MemLp (f.row i j k l) 2 μ := by
  have g (a b : ℝ) : MemLp (f.mode a b) 2 μ :=
    ((hu.const_mul (a:ℂ)).add (hv.const_mul (b:ℂ))).const_mul _
  unfold row
  split
  · exact g _ _
  split <;> exact g _ _

#print axioms row_int
end Correct

namespace Quasi.Surface.Quadratics
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (a : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods a.d Q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam) (v w : First.V) (t₀ : ℝ)

local notation "U" => fun w' x => Deformation.combine v w' (a.row t x) / (t₀:ℂ)

omit [CompactSpace X] in
theorem direction_mem : MemLp (U w) ⊤ (area ν) := by
  have bound (i : Fin 3) : MemLp (fun x => a.row t x i) ⊤ (area ν) :=
    (Lp.memLp (a.corrected i)).ae_eq (a.point_rep t i).symm
  simp only [Deformation.combine,div_eq_inv_mul]
  exact (memLp_finset_sum Finset.univ (f := fun i x =>
    ((w i : ℂ) - (v i : ℂ)*Complex.I) * a.row t x i)
    (fun i _ => (bound i).const_mul _)).const_mul _

include h in
theorem first_mem (i : Fin 3) : MemLp (grad p (q.firstRep c b.iso i)) 2 (area ν) := by
  have k := Correct.star_mem ((Lp.memLp (h.firstT c b.iso i)).ae_eq (h.firstT_ae c b.iso i))
  simpa only [star_star] using k

include h in
theorem aux_mem (i : Fin 2) : MemLp (grad p (q.auxRep i)) 2 (area ν) := by
  have k := Correct.star_mem ((Lp.memLp (h.gluedE i)).ae_eq
    (q.aux_gradient_ae i (h.pair_meas i)))
  simpa only [star_star] using k

theorem row_integrable (i : Fin 3) :
    Correct.RowInt (area ν) (U w) (U (-w)) (grad p (q.firstRep c b.iso i))
      ((a.auxModes c h s l hl w t₀).b i) := by
  let d := a.auxModes c h s l hl w t₀
  exact Correct.row_int (a.direction_mem t v w t₀) (a.direction_mem t v (-w) t₀)
    (first_mem (b:=b) c h i)
    (Correct.Ortho.row_mem (f:=d.gradients) (aux_mem h 0) (aux_mem h 1) d.i d.j d.k i)

#print axioms row_integrable
#print axioms direction_mem
#print axioms first_mem
end Quasi.Surface.Quadratics
end
end Bolza
