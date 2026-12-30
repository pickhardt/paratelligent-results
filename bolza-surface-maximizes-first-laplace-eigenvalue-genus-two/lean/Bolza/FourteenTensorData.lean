import FourteenTensorBase

/-! Explicit coefficient tensors for the third and fifth brackets.
The middle coefficient of the quartic can be arbitrary. It is retained
in the tensor norm throughout the proof. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

def third (p : Quintic) (i j : Bool) : ℂ :=
  match i,j with
  | false,false => -40 * p.υ
  | true,true => -40 * p.σ
  | _,_ => -20 * p.τ

def fifth (p : Quintic) (n₂ : ℂ) (i j k l : Bool) : ℂ :=
  match i.toNat + j.toNat + k.toNat + l.toNat with
  | 0 => p.n0
  | 1 => p.n1 / 4
  | 2 => n₂ / 6
  | 3 => p.n3 / 4
  | _ => p.n4

/-- The synthesis map C takes a linear combination of the two monic
forms to that same differential's coordinates in an orthonormal basis.
The two squared norms use all ordered tensor components in this basis. -/
structure Data (p : Quintic) (r v : ℝ) where
  C : Change
  n₂ : ℂ
  r_nonneg : 0 ≤ r
  v_nonneg : 0 ≤ v
  norm₃ : mass₂ (adapt₂ C (third p)) = r^2
  norm₅ : mass₄ (adapt₄ C (fifth p n₂)) = v^2

theorem third_mass (p : Quintic) :
    mass₂ (third p) = (40*‖p.υ‖)^2 + 2*(20*‖p.τ‖)^2 + (40*‖p.σ‖)^2 := by
  simp only [mass₂,mass,both,square,third,Complex.norm_mul,norm_neg,Complex.norm_ofNat]
  ring

theorem fifth_mass (p : Quintic) (n₂ : ℂ) :
    mass₄ (fifth p n₂) = ‖p.n0‖^2 + ‖p.n1‖^2/4 + ‖n₂‖^2/6 + ‖p.n3‖^2/4 + ‖p.n4‖^2 := by
  norm_num [mass₄,mass₃,mass₂,mass,both,square,fifth,
    norm_div,Complex.norm_ofNat]
  ring

#print axioms third_mass
#print axioms fifth_mass
end
end Bolza.ChartTensor
