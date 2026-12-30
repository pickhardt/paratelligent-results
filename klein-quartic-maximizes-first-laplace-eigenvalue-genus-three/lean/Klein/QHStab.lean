import QHFixed
import QHRoots

/-! The fiber over any image of the coordinate vertex has size at most seven.
Dividing by a fixed representative identifies the fiber with a subset of
the normalized vertex stabilizer. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

namespace FixedVertex

theorem undo (A : M) (p : Triple) : paint (adj A) (paint A p) = det A • p := by
  have r : ((2:Fin 3)+2) = 1 := rfl
  have s : ((1:Fin 3)+2) = 0 := rfl
  have t : ((2:Fin 3)+1) = 0 := rfl
  have l : ((1:Fin 3)+1) = 2 := rfl
  funext i
  fin_cases i <;> simp [paint,det,adj,Fin.sum_univ_three,r,s,t,l] <;> ring

theorem redo (A : M) (p : Triple) : paint A (paint (adj A) p) = det A • p := by
  have r : ((2:Fin 3)+2) = 1 := rfl
  have s : ((1:Fin 3)+2) = 0 := rfl
  have t : ((2:Fin 3)+1) = 0 := rfl
  have l : ((1:Fin 3)+1) = 2 := rfl
  funext i
  fin_cases i <;> simp [paint,det,adj,Fin.sum_univ_three,r,s,t,l] <;> ring

private theorem compose (A B : M) (p : Triple) :
    paint (mult A B) p = paint A (paint B p) := by
  funext i
  simp only [paint,mult,Fin.sum_univ_three]
  ring

theorem relative (r s : Automorphism)
    (e : SamePoint (paint s.A Pencil.X) (paint r.A Pencil.X)) :
    ∃ g : FixedVertex, ∀ p, SamePoint (paint s.A p) (paint r.A (paint g.A p)) := by
  obtain ⟨z,hz,he⟩ := e
  let A := (z * det r.A)⁻¹ • mult (adj r.A) s.A
  have nz := mul_ne_zero hz r.nonsingular
  have first : paint A Pencil.X = Pencil.X := by
    unfold A
    rw [Automorphism.scaled_paint,compose,he,paint_smul,undo,
        ← mul_smul z (det r.A),inv_smul_smul₀ nz]
  have eq (p : Triple) : paint s.A p = z • paint r.A (paint A p) := by
    unfold A
    rw [Automorphism.scaled_paint,compose,paint_smul,redo,smul_smul,smul_smul]
    have h : z * (z * det r.A)⁻¹ * det r.A = 1 := by
      rw [mul_right_comm,mul_inv_cancel₀ nz]
    rw [h,one_smul]
  have hn := mul_ne_zero (pow_ne_zero 4 hz) r.factor_ne
  have law (p : Triple) : klein (paint A p) = s.factor / (z^4 * r.factor) * klein p := by
    have h := congrArg klein (eq p)
    rw [s.factor_eq,klein_smul,r.factor_eq] at h
    rw [div_mul_eq_mul_div,eq_div_iff hn,h]
    ring
  exact ⟨⟨A,_,div_ne_zero s.factor_ne hn,law,first⟩,fun p => ⟨z,hz,eq p⟩⟩

end FixedVertex

theorem stabilizer (T : Type) [Fintype T] (f : T → Automorphism)
    (inj : ∀ i j, (∀ p : Triple, p ≠ 0 → klein p=0 →
      SamePoint (paint (f i).A p) (paint (f j).A p)) → i=j)
    (e : ∀ i j, SamePoint (paint (f i).A ![1,0,0]) (paint (f j).A ![1,0,0])) :
    Fintype.card T ≤ 7 := by
  cases isEmpty_or_nonempty T with
  | inl h => simp
  | inr h =>
    obtain ⟨u⟩ := h
    choose g hg using fun i => FixedVertex.relative (f u) (f i) (e i u)
    refine seven_bound T (fun i => (g i).δ) ?_ (fun i => (g i).seventh)
    intro i j eq
    have w := (g i).determined (g j) eq
    apply inj i j
    intro p _ _
    obtain ⟨a,ha,ea⟩ := hg i p
    obtain ⟨b,hb,eb⟩ := hg j p
    rw [w] at ea
    exact ⟨a/b,div_ne_zero ha hb,by rw [ea,eb,smul_smul,div_mul_cancel₀ _ hb]⟩

#print axioms stabilizer
end
end Klein.Stability.Tiles.Triangulation
