import MomentBare
import MomentSquare
import MomentOrbit

/-! # Unweighted Dirichlet traces of the two raw gradient families

Replace the auxiliary weight by one while propagating the generator
laws. Then both sums of squares descend independently of the choice of
frame, and neither calculation needs any coefficient test for the
quadratic differentials. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 19000
attribute [local instance] Model.meas Model.finite
attribute [local irreducible] Cub.Trace.reg

private def unweighted (s : State) : State := {s with density := 1}

private theorem change_frame {s t : State} (h : Framed s t) :
    Framed (unweighted s) (unweighted t) := by
  obtain ⟨a,ha,rfl|rfl⟩ := h
  · exact ⟨a,ha,Or.inl rfl⟩
  · exact ⟨a,ha,Or.inr rfl⟩

private theorem equal_sums {s t : State} (h : (unweighted s).Same (unweighted t)) :
    (∑ i, ‖s.g i‖^2) = (∑ i, ‖t.g i‖^2) ∧
    (∑ i, ‖s.h i‖^2) = (∑ i, ‖t.h i‖^2) := by
  have p := h.2.1
  have q := h.2.2.2.2
  simp only [State.energy,State.pairEnergy,unweighted] at p q
  exact ⟨by linarith only [p],by linarith only [q]⟩

variable {m : Model} (a : TriangleCover m Triangle.P Triangle.Q)

private theorem on_sectors (r : Raw m.μ) {g : Frame m.μ}
    (reach : Reach a g) (h : r.Law g) (k : Initial a r) (grad : Cert.gradientTest = true) :
    ∀ᵐ x ∂line, ∀ᵐ y ∂line, ∀ j : Fin 96,
    (∑ i, ‖r.g i (a.tiles.atPoint j x y)‖^2) = (∑ i, ‖(reference Cub.actual x y).g i‖^2) ∧
    (∑ i, ‖r.h i (a.tiles.atPoint j x y)‖^2) = (∑ i, ‖(reference Cub.actual x y).h i‖^2) := by
  have cov : Covariant g (fun x => unweighted (r.state x)) := by
    intro i
    exact (r.cov h i).mono (fun _ he => change_frame he)
  obtain ⟨w,e⟩ := Reach.words a reach
  have hv := a.ae 0 (ae_all_iff.mpr fun j => cov.word (w j))
  filter_upwards [e,hv,a.valid.lift_ae k] with x hx vx kx
  filter_upwards [hx,vx,kx] with y hy vy ky
  intro j
  rw [hy j]
  have eq := equal_sums ((vy j).trans (change_frame (ky.framed false)).same)
  simpa only [Raw.state,Raw.localAt,Fiber.bundle,disk,Cert.grad_T grad,Cert.corr_E grad,
    Triangle.radius,reference,defect] using eq

private theorem sector_scale {n : ℕ} (x y : ℝ) (hd : defect x y ≠ 0)
    (v : Fin n → ℂ) (d : ℝ) :
    Cub.Trace.area x y * 96 * (∑ i, ‖(defect x y : ℂ)*v i/(d:ℂ)‖^2) =
      Cub.Trace.weight x y * (4 * ∑ i, ‖v i‖^2) / d^2 := by
  have base : Cub.Trace.area x y * 96 * defect x y ^ 2 = Cub.Trace.weight x y * 4 := by
    change Triangle.jac Triangle.P Triangle.Q (x,y) * (4 / defect x y ^ 2) *
      96 * defect x y ^ 2 = 96 * Triangle.jac Triangle.P Triangle.Q (x,y) * 4
    field_simp
    ring
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_pow,
    mul_pow,sq_abs,← Finset.sum_div,← Finset.mul_sum]
  rw [← mul_div_assoc,← mul_assoc,base,mul_assoc]

private theorem total {n : ℕ} (p : Fin n → Lp ℂ 2 m.μ) (v : ℝ → ℝ → Fin n → ℂ)
    (d : ℝ) (l : ℕ)
    (norms : ∀ᵐ x ∂line, ∀ᵐ y ∂line, ∀ j : Fin 96,
      (∑ i, ‖p i (a.tiles.atPoint j x y)‖^2) =
      ∑ i, ‖(defect x y : ℂ) * v x y i / (d : ℂ)‖^2)
    (base : ∀ x y, Cub.trial.density l x y = Cub.Trace.weight x y * (4 * ∑ i, ‖v x y i‖^2)) :
    (∑ i, ‖p i‖^2) = Cub.I l / d^2 := by
  let t (i : Fin n) (x : m.X) := ‖p i x‖^2
  have hi (i : Fin n) : Integrable (t i) m.μ := by
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜:=ℝ) (p i) (p i))
  have val (i : Fin n) : (∫ x, t i x ∂m.μ) = ‖p i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,t]
  have hd := integrable_finset_sum Finset.univ (f:=t) (fun i _ => hi i)
  have summ := integral_finset_sum Finset.univ (f:=t) (fun i _ => hi i)
  simp only [val] at summ
  rw [← summ,a.tiles.transfer _ hd,Cub.I,← integral_div]
  apply integral_congr_ae
  filter_upwards [norms,rect_ae] with x hx hr
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hx,hr] with y hy he
  simp only [t,hy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_assoc]
  rw [base]
  exact sector_scale x y (defect_ne x y he) (v x y) d

theorem traces (r : Raw m.μ) {g : Frame m.μ} (reach : Reach a g) (h : r.Law g)
    (k : Initial a r) (grad : Cert.gradientTest = true) :
    (∑ i, ‖r.g i‖^2) = Cub.I 1 / Cub.actual.f^2 ∧
    (∑ i, ‖r.h i‖^2) = Cub.I 4 / Cub.actual.h^2 := by
  have base := on_sectors a r reach h k grad
  constructor
  · exact total a r.g Cub.Trace.grad _ 1
      (base.mono fun _ hx => hx.mono fun _ hy j => (hy j).1) Cub.Trace.densityGrad
  · exact total a r.h Cub.Trace.corr _ 4
      (base.mono fun _ hx => hx.mono fun _ hy j => (hy j).2) Cub.Trace.densityCorr

#print axioms traces
end
end Bolza.Moment
