import BAngleCorner
/-! Normalization of Lorentz data for a periodic boundary. -/
namespace Klein.Primitive.Lifted.Darts.Strip
open Real Project Half
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

/-- Tangent at time t. -/
def velocity (p u : Space) (t : ℝ) : Space := flow u p t

def translate (h : ℝ) (p : Space) : Space :=
  (cosh h * p.1 + sinh h * p.2.2, p.2.1, sinh h * p.1 + cosh h * p.2.2)

variable {p u : Space} {s : ℝ}

theorem flow_tangent (v : Moving p u) (t : ℝ) :
    lor (flow p u t) (velocity p u t) = 0 := by
  have a := v.tangent
  have b := v.point.1
  have c := v.speed
  simp only [velocity,flow,span,lor,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] at a b c ⊢
  linear_combination (cosh t ^2+sinh t ^2)*a+cosh t*sinh t*b+cosh t*sinh t*c

theorem B_flow (p u : Space) (t : ℝ) :
    B (flow p u t) = cosh t*B p + sinh t*B u := by
  simp [B,flow,span]
  ring

theorem K_flow (p u : Space) (t : ℝ) : K (flow p u t) (velocity p u t) = K p u := by
  unfold K velocity
  rw [B_flow,B_flow]
  simp only [flow,span,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (B p * u.2.1-p.2.1*B u) * cosh_sq_sub_sinh_sq t

theorem travel (g : phase p u s) (t : ℝ) :
    phase (flow p u t) (velocity p u t) (s+t) := by
  unfold phase
  rw [K_flow,velocity,B_flow,B_flow,cosh_add,sinh_add,← g.1,← g.2]
  constructor <;> ring

theorem translated (h : ℝ) (p : Space) : B (translate h p) = exp (-h)*B p := by
  rw [← cosh_sub_sinh]
  unfold B translate
  ring

theorem normal (h : ℝ) (p u : Space) : lor (translate h p) (translate h u) = lor p u := by
  simp only [lor,translate,dot]
  linear_combination (p.1*u.1-p.2.2*u.2.2) * cosh_sq_sub_sinh_sq h

theorem up (h : ℝ) (v : upper p) : upper (translate h p) := by
  have m : lor (translate h p) (translate h p) = 1 := by rw [normal,v.1]
  refine ⟨m,?_⟩
  have b : 0 < B (translate h p) := by rw [translated]; exact mul_pos (exp_pos _) (B_positive v)
  unfold B at b
  unfold lor dot at m
  nlinarith only [b,m,sq_nonneg (translate h p).2.1]

theorem move (g : phase p u s) (h : ℝ) :
    phase (translate h p) (translate h u) s := by
  have eq : K (translate h p) (translate h u) = exp (-h) * K p u := by
    unfold K
    rw [translated,translated]
    simp only [translate]
    ring
  unfold phase
  rw [eq,translated,translated,mul_left_comm,mul_left_comm (sinh s),g.1,g.2]
  exact ⟨rfl,rfl⟩

#print axioms travel
#print axioms move

end
end Klein.Primitive.Lifted.Darts.Strip

