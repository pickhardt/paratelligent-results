import MomentParityBase

/-! # Parity of the three symmetric first-variation matrices

Reflecting a mode triple conjugates its matrix. Simultaneously the
deformation axes undergo a signed permutation. Averaging each entry
commutes with these operations, leaving precisely the two parity laws. -/
namespace Bolza.Moment.State
open First
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000
set_option Elab.async false

private theorem sym (a b c : ℂ) : variation a b c = variation a c b := by
  rw [variation,variation,mul_assoc,mul_comm b c,← mul_assoc]

private theorem var_neg (a b c : ℂ) : variation a (-b) c = -variation a b c := by
  simp only [variation,mul_neg,neg_mul,Complex.neg_re]

private theorem var_neg' (a b c : ℂ) : variation a b (-c) = -variation a b c := by
  rw [sym,var_neg,sym]

private theorem axis_neg (s : State) (a : ℂ) : s.axis (-a) = (s.axis a).flip := by
  simp only [axis,variation,Quad.flip,mul_neg,neg_mul,Complex.neg_re]

private theorem end3 (a b c : ℂ) : ![a,b,c] 2 = c := rfl

private theorem n₀ : (2 : Fin 3) ≠ 0 := by decide
private theorem n₁ : (2 : Fin 3) ≠ 1 := by decide

private theorem first (s : State) (a : ℂ) : (mirror 0 s).axis a = (s.axis a).r₁ := by
  norm_num [axis,mirror,act,vect,Quad.r₁,end3,var_neg,var_neg']

private theorem second (s : State) (a : ℂ) : (mirror 1 s).axis a = (s.axis a).r₂ := by
  norm_num [axis,mirror,act,vect,Quad.r₂,end3,sym]

private theorem third (s : State) (a : ℂ) : (mirror 2 s).axis a = (s.axis a).r₃ := by
  norm_num [axis,mirror,act,vect,n₀,n₁,Quad.r₃,end3,var_neg,var_neg',sym]

private theorem law₁ (s : State) : (mirror 0 s).axes true =
    ⟨(s.axes true).X.r₁.flip,(s.axes true).Y.r₁,(s.axes true).Z.r₁.flip⟩ := by
  simp only [axes,if_true,first]
  norm_num [mirror,act,even,odd,end3,n₀,n₁,axis_neg]
  exact ⟨rfl,rfl⟩

private theorem law₂ (s : State) : (mirror 1 s).axes true =
    ⟨(s.axes true).Y.r₂.flip,(s.axes true).X.r₂.flip,(s.axes true).Z.r₂⟩ := by
  simp only [axes,if_true,second]
  norm_num [mirror,act,even,odd,end3,n₀,n₁,axis_neg]
  exact ⟨rfl,rfl⟩

private theorem law₃ (s : State) : (mirror 2 s).axes true =
    ⟨(s.axes true).Z.r₃.flip,(s.axes true).Y.r₃,(s.axes true).X.r₃.flip⟩ := by
  simp only [axes,if_true,third]
  norm_num [mirror,act,even,odd,end3,n₀,n₁,axis_neg]
  exact ⟨rfl,rfl⟩

private theorem odd₁ (s : State) : (mirror 0 s).axes false =
    ⟨(s.axes false).X.r₁,(s.axes false).Y.r₁.flip,(s.axes false).Z.r₁⟩ := by
  simp only [axes,Bool.false_eq_true,if_false,first]
  norm_num [mirror,act,even,odd,end3,n₀,n₁,axis_neg]
  rfl

private theorem odd₂ (s : State) : (mirror 1 s).axes false =
    ⟨(s.axes false).Y.r₂,(s.axes false).X.r₂,(s.axes false).Z.r₂.flip⟩ := by
  simp only [axes,Bool.false_eq_true,if_false,second]
  norm_num [mirror,act,even,odd,end3,n₀,n₁,axis_neg]
  rfl

private theorem odd₃ (s : State) : (mirror 2 s).axes false =
    ⟨(s.axes false).Z.r₃,(s.axes false).Y.r₃.flip,(s.axes false).X.r₃⟩ := by
  simp only [axes,Bool.false_eq_true,if_false,third]
  norm_num [mirror,act,even,odd,end3,n₀,n₁,axis_neg]
  rfl

private theorem inv_eq (a b : Quad) : a.flip = b ↔ a = b.flip := by
  have twice (v : Quad) : v.flip.flip = v := by simp [Quad.flip]
  constructor
  · intro h
    rw [← h,twice]
  · intro h
    rw [h,twice]

theorem parity {X : Type} (F : (X → ℝ) → ℝ) (f : X → State)
    (hneg : ∀ g : X → ℝ, F (-g) = -F g)
    (inv : ∀ i b, integralAxes F (fun x => mirror i (f x)) b = integralAxes F f b) :
    (integralAxes F f true).Even ∧ (integralAxes F f false).Odd := by
  have n (g : X → ℝ) : F (fun x => -(g x)) = -F g := hneg g
  have sign (u : X → Quad) : integralQuad F (fun x => (u x).flip) =
      (integralQuad F u).flip := by simp only [integralQuad,Quad.flip,n]
  have r (u : X → Quad) : integralQuad F (fun x => (u x).r₁) =
      (integralQuad F u).r₁ := by simp only [integralQuad,Quad.r₁,n]
  have v (u : X → Quad) : integralQuad F (fun x => (u x).r₂) =
      (integralQuad F u).r₂ := rfl
  have w (u : X → Quad) : integralQuad F (fun x => (u x).r₃) =
      (integralQuad F u).r₃ := by simp only [integralQuad,Quad.r₃,n]
  have a := inv 0 true
  have b := inv 1 true
  have c := inv 2 true
  have d := inv 0 false
  have e := inv 1 false
  have h := inv 2 false
  simp only [integralAxes,law₁,law₂,law₃,odd₁,odd₂,odd₃,sign,r,v,w,
    Triple.mk.injEq,inv_eq] at a b c d e h
  exact ⟨⟨a,⟨b.2.1,b.1,b.2.2⟩,⟨c.2.2,c.2.1,c.1⟩⟩,
    ⟨d,⟨e.2.1,e.1,e.2.2⟩,⟨h.2.2,h.2.1,h.1⟩⟩⟩

#print axioms parity
end
end Bolza.Moment.State
