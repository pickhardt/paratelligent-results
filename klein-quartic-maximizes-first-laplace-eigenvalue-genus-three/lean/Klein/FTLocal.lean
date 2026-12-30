import FTPath
import GDegree

/-! # Localization without a degree hypothesis

Normalize the chart using its derivative at zero. The three hypotheses
for continuation follow from the marked coordinates, the unique center
fiber, and avoidance of the outer sphere.
-/
namespace Klein
open Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem FenchelNielsen.endpoint_free (C : FenchelNielsen M) (P : E → M)
    (q : M) (J : E ≃L[ℝ] (Fin 12 → ℝ))
    (c : ContinuousOn (C.coord ∘ P) (closedBall (0 : E) 0.14))
    (d : HasFDerivAt (C.coord ∘ P) (J : E →L[ℝ] (Fin 12 → ℝ)) 0)
    (h : ∀ x : E, ‖x‖ ≤ 0.14 → P x = P 0 → x = 0)
    (b : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ = 0.14 → P x ≠ C.path (P 0) q t) :
    ∃ x : E, ‖x‖ < 0.14 ∧ P x = q := by
  let a := C.ball P q J c d
  have inj : Function.Injective a.target := J.symm.injective.comp C.marked
  have relate (x : E) : a.normalized x = a.target (P x) := rfl
  have cont : ContinuousOn a.normalized (closedBall 0 0.14) :=
    J.symm.continuous.comp_continuousOn c
  obtain ⟨x,hx,hit⟩ := Cubical.carry J (by norm_num : (0 : ℝ) < 0.14)
    a.normalized (a.target ∘ C.path (P 0) q) cont a.segment
    (by rw [Function.comp_apply,C.start,relate])
    (fun y hy eq => h _ hy (inj eq))
    (fun t ht y hy eq => b t ht _ hy (inj eq))
    a.derivative
  rw [Function.comp_apply,C.finish,relate] at hit
  exact ⟨x,hx,inj hit⟩

namespace MetricCase
variable {K x : X} {ls : ℕ → ℝ} {eig : X → ℝ} (a : MetricCase X M E K x ls)

theorem localize_free (sys : ∀ i, 3.92932 < ls i)
    (sorted : Monotone ls) (last : ls 18 < 4.19)
    (small : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → eig K ≤ eig (a.forget (a.P h)) → False) :
    ∃ h : E, a.forget (a.P h) = x ∧ ‖h‖ ≤ 0.065 := by
  obtain ⟨loc⟩ := a.marked.location (a.C.valid _)
  have hi := loc.above sys
  have close := loc.close a.reference sorted sys last
  obtain ⟨h,hb,hp⟩ := a.C.endpoint_free a.P a.target a.J a.continuous a.derivative
    (a.unique small) (a.avoid hi close)
  exact ⟨h,by rw [hp,a.finish],(a.narrow h hb.le (by rw [hp]; exact hi)).le⟩

theorem rigid_free (sys : ∀ i, 3.92932 < ls i) (hx : eig K ≤ eig x)
    (sorted : Monotone ls) (last : ls 18 < 4.19)
    (small : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → eig K ≤ eig (a.forget (a.P h)) → False) :
    x = K := by
  obtain ⟨h,he,hn⟩ := a.localize_free (eig:=eig) sys sorted last small
  have ez : h = 0 := by
    by_contra ne
    exact small h (norm_pos_iff.mpr ne) hn (by rwa [he])
  rw [← he,ez,a.base]

#print axioms FenchelNielsen.endpoint_free
#print axioms localize_free
#print axioms rigid_free
end MetricCase
end
end Klein
