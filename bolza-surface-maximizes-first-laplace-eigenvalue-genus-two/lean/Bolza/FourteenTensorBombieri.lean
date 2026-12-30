import FourteenTensorBinary
import FourteenTensorSymm

/-! For the symmetric tensors actually obtained, dehomogenization
amounts to counting the two, four or six ordered components. The
corresponding squared norm has reciprocal binomial weights. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

def extract₂ (x : Pair (Pair ℂ)) : Bin₂ :=
  ⟨x false false, 2 * x false true, x true true⟩

def extract₄ (x : Pair (Pair (Pair (Pair ℂ)))) : Bin₄ :=
  ⟨x false false false false, 4 * x false false false true, 6 * x false false true true,
    4 * x false true true true, x true true true true⟩

theorem quadratic (x : Pair (Pair ℂ)) (e : x true false = x false true) :
    mass₂ x = (extract₂ x).sq ∧
      ∀ z : Pair ℂ, (extract₂ x).poly (z false) (z true) = diagonal₂ z x := by
  constructor
  · simp only [mass₂,mass,both,square,Bin₂.sq,extract₂,e,Complex.norm_mul,Complex.norm_ofNat]
    ring
  · intro z
    simp only [Bin₂.poly,extract₂,diagonal₂,contract,id_eq,e]
    ring

theorem quartic (x : Pair (Pair (Pair (Pair ℂ))))
    (l : ∀ i j, x true false i j = x false true i j)
    (m : ∀ i j, x i true false j = x i false true j)
    (r : ∀ i j, x i j true false = x i j false true) :
    mass₄ x = (extract₄ x).sq ∧
      ∀ z : Pair ℂ, (extract₄ x).poly (z false) (z true) = diagonal₄ z x := by
  constructor
  · simp only [mass₄,mass₃,mass₂,mass,both,square,Bin₄.sq,extract₄,l,m,r,
      Complex.norm_mul,Complex.norm_ofNat]
    ring
  · intro z
    simp only [Bin₄.poly,extract₄,diagonal₄,diagonal₃,diagonal₂,contract,id_eq,l,m,r]
    ring

theorem third_orthonormal (p : Quintic) (C : Change) (R : Bin₂)
    (id₃ : ∀ z : Pair ℂ, R.poly (z false) (z true) =
      let u := monic C z false
      let v := monic C z true
      (-40) * (p.σ*v^2 + p.τ*u*v + p.υ*u^2)) :
    mass₂ (adapt₂ C (third p)) = R.sq := by
  obtain ⟨a,b⟩ := quadratic _ (third_symmetric C p true false)
  exact a.trans (congrArg Bin₂.sq (Bin₂.unique fun z =>
    (b z).trans ((third_diagonal p C z).trans (id₃ z).symm)))

theorem fifth_orthonormal (p : Quintic) (n₂ : ℂ) (C : Change) (R : Bin₄)
    (id₅ : ∀ z : Pair ℂ, R.poly (z false) (z true) =
      let u := monic C z false
      let v := monic C z true
      p.n4*v^4 + p.n3*u*v^3 + n₂*u^2*v^2 + p.n1*u^3*v + p.n0*u^4) :
    mass₄ (adapt₄ C (fifth p n₂)) = R.sq := by
  obtain ⟨a,b⟩ := quartic (adapt₄ C (fifth p n₂)) (fourth_left C p n₂ true false)
    (fun i => fourth_middle C p n₂ i true false)
    (fun i j => fourth_right C p n₂ i j true false)
  exact a.trans (congrArg Bin₄.sq (Bin₄.unique fun z =>
    (b z).trans ((fifth_diagonal p n₂ C z).trans (id₅ z).symm)))

#print axioms third_orthonormal
#print axioms fifth_orthonormal
end
end Bolza.ChartTensor
