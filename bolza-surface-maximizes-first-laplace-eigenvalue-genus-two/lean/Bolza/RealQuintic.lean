import GeoFibration

/-! Concrete compactified hyperelliptic curves. Regularity is demanded
at every finite root. A monic quintic has one additional simple branch
point in the reciprocal chart. -/
namespace Bolza.Geo
open PC Set
noncomputable section
set_option maxHeartbeats 1400000

structure Quintic where
  f : ℂ → ℂ
  monic : ∃ a b c d e : ℂ, ∀ x, f x = x^5 + a*x^4 + b*x^3 + c*x^2 + d*x + e
  simple : ∀ x, f x = 0 → deriv f x ≠ 0

namespace Quintic
def base : Quintic where
  f x := x^5-x
  monic := ⟨0,0,0,-1,0,by intro x; ring⟩
  simple x h := by
    have e := ((hasDerivAt_pow 5 x).sub (hasDerivAt_id' x)).deriv
    rw [e]
    norm_num
    intro g
    have k : x = 0 := by linear_combination (-5/4:ℂ) * h + (x/4)*g
    subst x
    norm_num at g

def target (a : Parameters) : Quintic where
  f := a.poly 1
  monic := ⟨0,a.b,a.c,-1,a.e,by intro x; unfold Parameters.poly; ring⟩
  simple x := a.regular 1 x (by simp)

variable (q : Quintic)
def rev (u : ℂ) := u^6 * q.f u⁻¹
abbrev Curve := Option {p : ℂ × ℂ // p.2^2 = q.f p.1}

def aff (p : ℂ × ℂ) : q.Curve := by
  classical
  exact if h : p.2^2 = q.f p.1 then some ⟨p,h⟩ else none

def inf (p : ℂ × ℂ) : q.Curve :=
  if p.1 = 0 then none else q.aff (p.1⁻¹,p.2/p.1^3)

theorem aff_eq (p : ℂ × ℂ) (h : p.2^2 = q.f p.1) :
    q.aff p = some ⟨p,h⟩ := by simp [aff,h]

theorem base_eq (a : Parameters) : base.f = a.poly (segment 0) := by
  funext x
  simp [Parameters.poly,base,segment]

theorem target_eq (a : Parameters) : (target a).f = a.poly (segment 1) := by
  funext x
  simp [target,segment]

theorem rev_eq {a : Parameters} {z : ParamDisk} (h : q.f = a.poly z) :
    q.rev = a.reciprocalFamily z := by
  funext u
  by_cases k : u = 0
  · simp [k,rev,Parameters.reciprocalFamily]
  rw [rev,h,a.reciprocalFamily_eq _ _ k]

/-- A topological model of a compactified curve, compared in both charts. -/
structure Charts (Z : Type) [TopologicalSpace Z] where
  point : q.Curve ≃ Z
  aff_cont : ContinuousOn (point ∘ q.aff) {p : ℂ × ℂ | p.2^2 = q.f p.1}
  inf_cont : ContinuousOn (point ∘ q.inf) {p : ℂ × ℂ | p.2^2 = q.rev p.1}

#print axioms base
#print axioms target
end Quintic
end
end Bolza.Geo
