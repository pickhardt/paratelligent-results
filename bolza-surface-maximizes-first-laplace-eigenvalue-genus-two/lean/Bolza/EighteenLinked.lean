import EighteenCorrection
import EighteenMass

/-! # The two correcting functions and their gradients on the trial domain

One pair of orthogonal functions, a pair of orthogonal gradients
and the same three coordinates give the three rows. This determines
both quadratic norms. The energy estimates use the actual
derivatives in the variational tests, one test at a time. -/
namespace Bolza.Correct
open MeasureTheory Deformation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    {w B cost lam A D t : ℝ}

def Ortho.row (u : Ortho μ D) (i j k : ℝ) (l : Fin 3) :=
  if l = 0 then u.mode ((-Real.sqrt 3/2)*i) (-i/2) else
  if l = 1 then u.mode ((-Real.sqrt 3/2)*j) (j/2) else u.mode 0 k

theorem Ortho.rows (u : Ortho μ D) (i j k : ℝ) :
    avg (fun l => ∫ x, ‖u.row i j k l x‖^2 ∂μ) = u.average i j k := by
  simp [avg,Ortho.row,Ortho.average]

structure Modes (μ : Measure X) (w B cost lam A : ℝ) where
  values : Ortho μ 1
  gradients : Ortho μ (lam+3*A)
  i : ℝ
  j : ℝ
  k : ℝ
  coordinates : w^2 = i^2+j^2+k^2
  mass : B = values.average i j k
  dirichlet : cost = gradients.average i j k

namespace Modes
variable (q : Modes μ w B cost lam A)

def correction : Correction w B cost lam A :=
  Pair.correction {
    X := X, ν := μ, values := q.values, gradients := q.gradients,
    i := q.i, j := q.j, k := q.k, coordinates := q.coordinates, mass := q.mass,
    dirichlet := q.dirichlet}

def b := q.gradients.row q.i q.j q.k

theorem cost_eq : avg (fun l => ∫ x, ‖q.b l x‖^2 ∂μ) = cost :=
  (q.gradients.rows q.i q.j q.k).trans q.dirichlet.symm

open MassField
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ]

theorem correction_eq (ψ : Fin 3 → C(X,ℝ))
    (form : ∀ l x, (ψ l x : ℂ) = (t:ℂ)*q.values.row q.i q.j q.k l x) :
    areaInt μ (sq ψ) = B*t^2 := by
  have term (l : Fin 3) : areaInt μ (ψ l ^ 2) =
      t^2 * (∫ x, ‖q.values.row q.i q.j q.k l x‖^2 ∂μ) := by
    change (∫ x, (ψ l x)^2 ∂μ) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have h := congrArg (fun z : ℂ => ‖z‖^2) (form l x)
    simpa only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h
  rw [q.mass,← Ortho.rows]
  unfold MassField.sq avg
  rw [map_smul,map_add,map_add,smul_eq_mul,term,term,term]
  ring

#print axioms correction_eq
end Modes

variable {p : X → ℂ → X} {d : Metric μ ν t}
structure Row (d : Metric μ ν t) (test : Test μ ν p) (J : X ≃ᵐ X)
    (m n a b : X → ℂ) where
  frames : ∀ x, ∃ r : ℂ, ‖r‖ = 1 ∧ m (J x) = r^2*conj (n x) ∧
    a (J x) = r*conj (a x) ∧ b (J x) = -(r*conj (b x))
  pull : ∀ x, ∃ h : ℂ, a x+t*b x = h+d.bel x*conj h ∧
    ‖h‖^2 = Real.exp (2*d.u x)*‖test.g x‖^2
  ia : Integrable (fun x => ‖a x‖^2) μ
  ib : Integrable (fun x => ‖b x‖^2) μ
  iw : Integrable (fun x => weight (m x) (n x) (a x)) μ
  iv : Integrable (fun x => V (m x) (a x) (a x)+V (n x) (a x) (a x)) μ
  ic : Integrable (fun x => V (m x) (a x) (b x)-V (n x) (a x) (b x)) μ

theorem Row.energy_bound {test : Test μ ν p} {J : X ≃ᵐ X} {m n a b : X → ℂ}
    (u : Row d test J m n a b) (mp : MeasurePreserving J μ μ)
    (bel : ∀ x, d.bel x = (t:ℂ)*m x) (small : ∀ x, ‖m x+n x‖ ≤ 3.424*t)
    (ht : 0 < t) (hT : t ≤ 0.04) :
    test.E ≤ (∫ x, ‖a x‖^2 ∂μ) + (t^2+8*t^4)*(∫ x, ‖b x‖^2 ∂μ) +
      (2*t^2+27*t^4)*(∫ x, weight (m x) (n x) (a x) ∂μ) +
      (t/2)*(∫ x, V (m x) (a x) (a x)+V (n x) (a x) (a x) ∂μ) +
      t^2*(∫ x, V (m x) (a x) (b x)-V (n x) (a x) (b x) ∂μ) := by
  let f (x : X) := energy t (m x) (a x+t*b x)
  have sup (x : X) : ‖m x‖ ≤ 0.535 := by
    have s := d.small x
    rw [bel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at s
    exact le_of_mul_le_mul_left (s.trans_eq (mul_comm _ _)) ht
  obtain ⟨hf₀,back⟩ := transfer d ht hT bel u.pull test.dir
  have hf : Integrable f μ := hf₀
  have hg : Integrable (fun x => f (J x)) μ :=
    (mp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have k := integrate t hf hg u.ia u.ib u.iw u.iv u.ic (by
    intro x
    obtain ⟨r,hr,hm,ha,hb⟩ := u.frames x
    have z := sup (J x)
    rw [hm,norm_mul,norm_pow,hr,one_pow,one_mul,Complex.norm_conj] at z
    unfold f
    rw [hm,ha,hb,flip_sum,flip _ _ _ hr]
    exact pair_bound _ _ _ _ _ ht.le hT (sup x) z (small x))
  have e : (∫ x, f x ∂μ) = test.E := back
  rw [mp.integral_comp' f,e] at k
  rwa [show (test.E+test.E)/2 = test.E by ring] at k

#print axioms Row.energy_bound
end
end Bolza.Correct
