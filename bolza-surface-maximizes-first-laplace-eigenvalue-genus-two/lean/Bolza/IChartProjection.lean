import IChartRemoval
import RealCurveSeparation
import RealConformal
import WStokesShift

/-! # A first-order criterion on the ordinary locus

It suffices to check complex differentiability of the abscissa at the
center of each ordinary disk. Recentring propagates it to ordinary
points throughout every disk. The missing fibers, including infinity,
are filled by the removable singularity theorem in the two algebraic
patches. Conversely, the derivative at each ordinary center is nonzero.
-/
namespace Bolza.Crossing
open Geo.Quintic Filter Topology Set Metric Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

def OrdinaryProjection (Y : Geo.Quintic) (p : Y.Curve → ℂ → Y.Curve) : Prop :=
  ∀ x, x ≠ none → Y.f (Y.xCoord x) ≠ 0 →
    DifferentiableAt ℂ (fun z => Y.xCoord (p x z)) 0

variable {Y : Geo.Quintic} {p : Y.Curve → ℂ → Y.Curve} (c : Centered p)
include c

theorem OrdinaryProjection.at_finite (a : OrdinaryProjection Y p)
    (x : Y.Curve) {t : ℂ} (h : t ∈ ball (0:ℂ) 1) {q : locusOf Y.f}
    (e : p x t = Y.front q) (n : q.val.2 ≠ 0) :
    DifferentiableAt ℂ (fun z => Y.xCoord (p x z)) t := by
  obtain ⟨r,_,b⟩ := c.move x t h
  have D : DifferentiableAt ℂ (fun z => Y.xCoord (p (p x t) z)) (shift t r t) := by
    rw [shift_zero]
    apply a
    · rw [e,Y.front_some]
      exact Option.some_ne_none _
    · rw [e,Y.front_some]
      change Y.f q.val.1 ≠ 0
      rw [← show q.val.2 ^ 2 = Y.f q.val.1 from q.property]
      exact pow_ne_zero _ n
  apply (D.comp t (Poincare.shift_diff h r)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds h] with z hz
  exact congrArg Y.xCoord (b z hz).symm

theorem OrdinaryProjection.forward (a : OrdinaryProjection Y p) : Forward Y p := by
  intro x
  rcases x with _|q
  · right
    apply Parameter.extend c none Y.back_open (fun _ => rfl) Y.origin Y.origin_infinity
      Y.analytic_rev (by
        change Y.rev 0 = 0 → deriv Y.rev 0 ≠ 0
        rw [Y.rev_deriv]
        exact fun _ => one_ne_zero)
    intro J t h k n
    have u : (J t).val.1 ≠ 0 := by
      intro b
      exact n (congrArg Prod.snd (Y.back_origin (J t) b))
    obtain ⟨q,eq,w⟩ := Y.backward_chart (J t) u
    have d := a.at_finite c none h (k.self_of_nhds.trans w.symm)
      (by rw [eq]; exact div_ne_zero n (pow_ne_zero _ u))
    have v : Y.xCoord (p none t) ≠ 0 := by
      rw [k.self_of_nhds,← w,Y.front_some]
      change q.val.1 ≠ 0
      rw [eq]
      exact inv_ne_zero u
    apply (d.inv v).congr_of_eventuallyEq
    filter_upwards [k] with s H
    change (J s).val.1 = (Y.xCoord (p none s))⁻¹
    rw [H]
    by_cases z : (J s).val.1 = 0
    · unfold back inf
      simp [z,Geo.Quintic.xCoord]
    · obtain ⟨Q,E,W⟩ := Y.backward_chart (J s) z
      rw [← W,Y.front_some]
      change (J s).val.1 = Q.val.1⁻¹
      rw [E]
      exact (inv_inv _).symm
  · left
    have lift := Parameter.extend (P:=Y.f) (L:=Y.aff) c (some q) Y.front_open (fun _ => rfl)
      q (Y.front_some q) Y.analytic_f (Y.simple _) (by
        intro J t h k n
        apply (a.at_finite c (some q) h k.self_of_nhds n).congr_of_eventuallyEq
        filter_upwards [k] with s H
        rw [H,Y.front_some]
        rfl)
    obtain ⟨u,v,f,g,_,e,m⟩ := lift
    exact ⟨u,v,f,g,e,m⟩

theorem Forward.ordinary_derivative (a : Forward Y p) (x : Y.Curve)
    (h : x ≠ none) (n : Y.f (Y.xCoord x) ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ HasDerivAt (fun z => Y.xCoord (p x z)) t 0 := by
  rcases x with _|⟨⟨z,w⟩,e⟩
  · exact (h rfl).elim
  · have b : w ^ 2 = Y.f z := e
    have nw : w ≠ 0 := by
      intro m
      apply n
      change Y.f z = 0
      rw [← b,m]
      norm_num
    rw [← Y.aff_eq (z,w) b]
    obtain ⟨Z,y,A,B,d,_,_,_,E,M⟩ := a.regular c z w b nw
    have H : ∀ᶠ r in 𝓝 z, (fun s => Y.xCoord (p (Y.aff (z,w)) s)) (Z r) = r := by
      filter_upwards [M,E] with r m k
      rw [m,Y.aff_eq _ k]
      rfl
    have dz : HasStrictDerivAt Z (deriv Z z) z := A.hasStrictFDerivAt.hasStrictDerivAt
    have D := (dz.to_local_left_inverse (g := fun s => Y.xCoord (p (Y.aff (z,w)) s)) d H).hasDerivAt
    rw [B] at D
    exact ⟨_,inv_ne_zero d,D⟩

theorem ordinary_iff_forward : OrdinaryProjection Y p ↔ Forward Y p := by
  refine ⟨OrdinaryProjection.forward c,fun a x h n => ?_⟩
  obtain ⟨_,_,k⟩ := a.ordinary_derivative c x h n
  exact k.differentiableAt

#print axioms ordinary_iff_forward
end
end Bolza.Crossing
