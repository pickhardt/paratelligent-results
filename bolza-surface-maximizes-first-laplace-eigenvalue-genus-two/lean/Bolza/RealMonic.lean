import RealMonicGram

/-!
Extend the periods of the two monic differentials linearly to their
L² span. The two Riemann relations on the entire holomorphic subspace
follow from the reference marking on those generators and their measured
Gram matrix.
-/
namespace Bolza.Geo.Density
open MeasureTheory PeriodSym.Curve PeriodHodge RealL2
open Complex (I)
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {ρ : Point → ℝ} (d : Density ρ)

def basis : Basis (Fin 2) ℂ d.space := Basis.span d.independent

theorem basis_eq (i : Fin 2) : d.basis i = ⟨d.mode i,d.mode_mem i⟩ :=
  Subtype.ext (Basis.span_apply d.independent i)

theorem expansion (x : d.space) : ∃ a b : ℂ, x = a • d.basis 0 + b • d.basis 1 := by
  refine ⟨d.basis.repr x 0, d.basis.repr x 1, ?_⟩
  simpa only [Fin.sum_univ_two] using (d.basis.sum_repr x).symm

def period (r : Reference) : d.space →ₗ[ℂ] Ambient := d.basis.constr ℂ r.raw

theorem period_basis (r : Reference) (i : Fin 2) : d.period r (d.basis i) = r.raw i :=
  d.basis.constr_basis ℂ r.raw i

theorem period_mode (r : Reference) (i : Fin 2) :
    d.period r ⟨d.mode i,d.mode_mem i⟩ = r.raw i := by
  rw [← d.basis_eq, d.period_basis]

variable {r : Reference} (p : r.Canonical)
include p

theorem isotropic (x y : d.space) : cross (d.period r x) (d.period r y) = 0 := by
  obtain ⟨a,b,rfl⟩ := d.expansion x
  obtain ⟨c,e,rfl⟩ := d.expansion y
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,d.period_basis,p.iso,mul_zero,zero_add]

theorem riemann_basis (i j : Fin 2) :
    cross (r.raw i) (bar (r.raw j)) = -2 * I * ⟪(d.basis j).val,(d.basis i).val⟫_ℂ := by
  have ne : factor ≠ 0 := div_ne_zero Complex.I_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply mul_left_cancel₀ ne
  rw [p.gram, d.basis_eq, d.basis_eq]
  exact (d.mode_normalization i j).symm

theorem riemann (x y : d.space) :
    cross (d.period r x) (bar (d.period r y)) = -2 * I * ⟪y.val,x.val⟫_ℂ := by
  have add (u v : Ambient) : bar (u + v) = bar u + bar v := by
    funext k; simp [bar]
  have mul (a : ℂ) (u : Ambient) : bar (a • u) = conj a • bar u := by
    funext k; simp [bar]
  obtain ⟨a,b,rfl⟩ := d.expansion x
  obtain ⟨c,e,rfl⟩ := d.expansion y
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,d.period_basis,add,mul,d.riemann_basis p,Submodule.coe_add,
    Submodule.coe_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right]
  ring

#print axioms period_mode
#print axioms isotropic
#print axioms riemann
end
end Bolza.Geo.Density
