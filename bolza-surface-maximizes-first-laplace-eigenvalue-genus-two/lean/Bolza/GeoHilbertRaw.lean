import GeoHilbertEnergy

/-! Use smooth Stokes and the ordinary smooth Hodge decomposition to
construct the complete-space data. The two operators on smooth inputs
agree with the original operators, including the conjugated derivative. -/
namespace Bolza.GeoHilbert.Raw
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
variable {U A : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] (r : Raw U A)

def smooth : Smooth U r.W where
  eta := r.eta
  orthonormal := r.orthonormal
  del := r.W.subtypeₗᵢ
  tests := r.tests
  dense := r.dense
  j := r.jTests
  involution := by
    intro x
    obtain ⟨a,rfl⟩ := r.onto x
    rw [r.jTests_toTest, r.jTests_toTest, r.involution]
  stokes := by
    intro x y
    obtain ⟨a,rfl⟩ := r.onto x
    obtain ⟨b,rfl⟩ := r.onto y
    rw [r.jTests_toTest, r.jTests_toTest]
    exact r.stokes a b
  hol := r.hol
  riemannRoch := r.riemannRoch
  eta_mem := r.eta_mem
  closed := by
    intro y hy x
    obtain ⟨a,rfl⟩ := r.onto x
    exact r.closed y hy a
  forms := r.forms
  dense_forms := r.dense_forms
  hodge := by
    intro x hx
    obtain ⟨a,y,hy,e⟩ := r.hodge x hx
    exact ⟨r.toTest a,y,hy,e⟩

variable [CompleteSpace U]

theorem del_toW (a : A) : r.smooth.data.del (r.toW a) = r.del a := rfl

theorem J_toW (a : A) : r.smooth.data.J (r.toW a) = r.toW (r.j a) := by
  have h : r.smooth.data.J (r.toW a) = (r.jTests (r.toTest a) : r.W) :=
    r.smooth.J_apply (r.toTest a)
  rw [h, r.jTests_toTest]
  rfl

theorem bar_toW (a : A) : r.smooth.data.del (r.smooth.data.J (r.toW a)) = r.del (r.j a) := by
  rw [r.J_toW, r.del_toW]

#print axioms smooth
#print axioms del_toW
#print axioms bar_toW
end
end Bolza.GeoHilbert.Raw
