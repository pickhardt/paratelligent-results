import MWFrame
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

theorem periodic (C : Family l) (i : ℕ) : Function.Periodic (C.tangent i) (l i) := by
  intro s
  obtain ⟨ε,hε,lo⟩ := C.shortest
  let d := ε/3
  have hd : 0 < d := by unfold d; positivity
  have h : C.proj (C.path i s) (ray d (C.tangent i (s+l i))) =
      C.proj (C.path i s) (ray d (C.tangent i s)) := by
    have e := C.exponential i (s+l i) d
    rw [C.primitive i s,add_right_comm,C.primitive i (s+d)] at e
    exact e.trans (C.exponential i s d).symm
  by_contra ne
  have sep : ray d (C.tangent i (s+l i)) ≠ ray d (C.tangent i s) := by
    intro e
    have h₁ : sinh d * (C.tangent i (s+l i)).1 = sinh d * (C.tangent i s).1 :=
      congrArg (fun p : Space => p.2.1) e
    have h₂ : sinh d * (C.tangent i (s+l i)).2 = sinh d * (C.tangent i s).2 :=
      congrArg (fun p : Space => p.2.2) e
    exact ne (Prod.ext (mul_left_cancel₀ (sinh_pos_iff.mpr hd).ne' h₁)
      (mul_left_cancel₀ (sinh_pos_iff.mpr hd).ne' h₂))
  obtain ⟨k,n,hn,he⟩ := C.toCover.motion (Primitive.Lifted.valid (C.speed _ _) d) (Primitive.Lifted.valid (C.speed _ _) d) h sep
  have r : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := le_mul_of_one_le_left (C.positiveLength k).le r
  have b := triangle (C.speed i (s+l i)) (C.speed i s) d d
  rw [abs_of_pos hd] at b
  have b' := he.trans b
  rw [cosh_le_cosh,abs_of_pos (lt_of_lt_of_le (C.positiveLength k) a),
    abs_of_pos (add_pos hd hd)] at b'
  unfold d at b'
  linarith only [a,b',lo k,hε]

/-- The composition of two exponential charts on one oriented
geodesic is the boost along that geodesic. -/
def Recenter (C : Family l) : Prop :=
  ∀ i s p, (chart C i s).map p =
    (chart C i 0).map (p.1,sinh s * time p + cosh s * p.2)

theorem slide (r : Recenter C) (i : ℕ) (s : ℝ) (p : Plane) :
    (chart C i s).map p = (chart C i 0).map (Fermi.plane p.1 (s+long p)) := by
  rw [r]
  congr 1
  have e : Fermi.root p.1 * sinh (long p) = p.2 := congrArg Prod.snd (inverse p)
  have f := Fermi.time_eq p.1 (long p)
  rw [inverse] at f
  refine Prod.ext rfl ?_
  dsimp only [Fermi.plane]
  rw [sinh_add,f]
  linear_combination -cosh s * e

theorem wrap (r : Recenter C) (i : ℕ) (x : ℝ) :
    Function.Periodic (fun t => (chart C i 0).map (Fermi.plane x t)) (l i) := by
  have eq (t : ℝ) : (chart C i t).map (x,0) = (chart C i 0).map (Fermi.plane x t) := by
    simpa [long] using slide r i t (x,0)
  intro s
  dsimp only
  rw [←eq,←eq]
  change C.proj (C.path i (s+l i)) (_,rot (C.tangent i (s+l i)) _) =
    C.proj (C.path i s) (_,rot (C.tangent i s) _)
  rw [C.primitive,periodic C i s]

#print axioms wrap

end Window
end
end Klein.Spline.Deck.Patches
