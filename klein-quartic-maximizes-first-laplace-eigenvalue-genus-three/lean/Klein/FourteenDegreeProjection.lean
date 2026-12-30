import FourteenDegree
import FourteenDegreeCoordinates

/-! Specialization to the closed harmonic ball and the straight
Fenchel–Nielsen segment. The only derivative used is at zero.
The differential can be supplied in any local tangent coordinates. -/
namespace Klein.FenchelNielsen
open Set Metric Filter Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : FenchelNielsen M) (P : E → M)

abbrev Domain (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0 : E) 0.14)

def origin (E : Type) [NormedAddCommGroup E] : Domain E :=
  ⟨0,by simp; norm_num⟩

def radius (x : Domain E) : ℝ := ‖x.val‖

omit [NormedSpace ℝ E] in
theorem range_radius (x : Domain E) : 0 ≤ radius x ∧ radius x ≤ 0.14 :=
  ⟨norm_nonneg _,by simpa only [radius,mem_closedBall,dist_zero_right] using x.property⟩

omit [NormedSpace ℝ E] in
theorem zero_radius : radius (origin E) = 0 := norm_zero

omit [NormedSpace ℝ E] in
theorem definite (x : Domain E) (h : radius x = 0) : x = origin E :=
  Subtype.ext (norm_eq_zero.mp h)

theorem chain {u : E → E} {v : E → Fin 12 → ℝ}
    {J : E ≃L[ℝ] E} {A : E ≃L[ℝ] (Fin 12 → ℝ)}
    (e : C.coord ∘ P =ᶠ[𝓝 0] v ∘ u)
    (du : HasFDerivAt u (J : E →L[ℝ] E) 0)
    (dv : HasFDerivAt v (A : E →L[ℝ] (Fin 12 → ℝ)) (u 0)) :
    HasFDerivAt (C.coord ∘ P) (J.trans A : E →L[ℝ] (Fin 12 → ℝ)) 0 :=
  (dv.comp 0 du).congr_of_eventuallyEq e

variable (q : M) (J : E ≃L[ℝ] (Fin 12 → ℝ))
    (c : ContinuousOn (C.coord ∘ P) (closedBall (0 : E) 0.14))
    (d : HasFDerivAt (C.coord ∘ P) (J : E →L[ℝ] (Fin 12 → ℝ)) 0)

def ball : HarmonicBall (fun x : Domain E => P x.val) radius (origin E)
    (C.path (P 0) q) C.coord E where
  encode := Equiv.refl _
  center := rfl
  norm_eq _ := rfl
  marked := C.marked
  straight s hs := by rw [C.start,C.finish]; exact C.straight _ _ s hs
  F := C.coord ∘ P
  agrees _ := rfl
  cont := c
  J := J
  regular := d

variable [FiniteDimensional ℝ E] (D : BrouwerDegree E)

def data : DegreeData (fun x : Domain E => P x.val) radius (origin E)
    (C.path (P 0) q) :=
  (C.ball P q J c d).toDegree D

include J c d D in
theorem endpoint (h : ∀ x : E, ‖x‖ ≤ 0.14 → P x = P 0 → x = 0)
    (b : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, ‖x‖ = 0.14 → P x ≠ C.path (P 0) q t) :
    ∃ x : E, ‖x‖ < 0.14 ∧ P x = q := by
  have u : ∀ x : Domain E, P x.val = P (origin E).val → x = origin E :=
    fun x e => Subtype.ext (h x.val (range_radius x).2 e)
  obtain ⟨x,hx,e⟩ := (C.ball P q J c d).interior_endpoint D u (C.start _ _)
    (fun s hs ht x hx => b s ⟨hs,ht⟩ x.val hx)
  rw [C.finish] at e
  exact ⟨x.val,hx,e⟩

#print axioms chain
#print axioms range_radius
#print axioms definite
#print axioms ball
#print axioms data
#print axioms endpoint
end
end Klein.FenchelNielsen
