import PeriodSym
import PeriodHodge

/-! Recover the pairing formula by projecting the two first-order
columns with the same Hodge splitting used for the nonlinear periods.
Only three distinct entries have to be identified on the surface. -/
namespace Bolza.PeriodSym
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]

structure HodgeProducts (d : PeriodHodge H U V Y W) where
  Q : Type
  [qg : NormedAddCommGroup Q]
  [qs : InnerProductSpace ℂ Q]
  products : Products Q
  mass : Mass products
  parseval : ∀ v : V, v ∈ d.K →
    ‖v‖^2 = ‖d.cup (d.eta 0) v‖^2 + ‖d.cup (d.eta 1) v‖^2
  expansion : ∀ h : H, ∃ u v w : ℂ,
    let q := u • products.x + v • products.y + w • products.z
    ‖q‖ = ‖h‖ ∧
    d.cup (d.eta 0) (d.M h (d.eta 0)) = ⟪q,products.x⟫_ℂ ∧
    d.cup (d.eta 0) (d.M h (d.eta 1)) = ⟪q,products.y⟫_ℂ ∧
    d.cup (d.eta 1) (d.M h (d.eta 1)) = ⟪q,products.z⟫_ℂ

namespace HodgeProducts
variable {d : PeriodHodge H U V Y W} (a : HodgeProducts d)
attribute [local instance] HodgeProducts.qg HodgeProducts.qs

include a in
theorem column (h : H) (i : Fin 2) : ‖d.col i (d.L h)‖^2 =
    ‖d.cup (d.eta 0) (d.M h (d.eta i))‖^2 +
    ‖d.cup (d.eta 1) (d.M h (d.eta i))‖^2 := by
  rw [d.lin, a.parseval (d.P (d.M h (d.eta i))) (d.mem (d.M h (d.eta i))),d.coordinate,d.coordinate]

def evidence : Evidence d.L where
  Q := a.Q
  products := a.products
  mass := a.mass
  identify := by
    intro h
    obtain ⟨u,v,w,n,b,c,e⟩ := a.expansion h
    refine ⟨u,v,w,n,?_⟩
    let q := u • a.products.x + v • a.products.y + w • a.products.z
    change ‖d.L h‖^2 = a.products.paired q
    rw [d.frob,a.column h 0,a.column h 1,d.commute h (d.eta 1) (d.eta 0),b,c,e]
    unfold Products.paired
    rw [norm_inner_symm a.products.x q, norm_inner_symm a.products.y q,
        norm_inner_symm a.products.z q]
    dsimp only [q]
    ring

theorem scalar (h : H) : a.products.trace * ‖h‖^2 = 3*‖d.L h‖^2 :=
  a.evidence.scalar h

#print axioms evidence
#print axioms scalar
end HodgeProducts
end
end Bolza.PeriodSym
