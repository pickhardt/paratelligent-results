import ProjResult
import EighteenTrial

/-! # Arbitrary unit vectors in the first eigenspace

Use the same scalar representatives and differential fields as in
the moment computation. Their two Gram matrices give the area mass
and the original Dirichlet energy of each real linear combination.
Spectral support removes the constant component. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

open scoped InnerProductSpace

def trialValue (q : Realization ν p charts) (c : Tube.Centered p)
    (b : MirrorGerm p q.orbit.mirrors) (u : First.V) (x : X) :=
  ∑ i, u i * q.firstRep c b.iso i x

def trialSlope (q : Realization ν p charts) (c : Tube.Centered p)
    (b : MirrorGerm p q.orbit.mirrors) (u : First.V) (x : X) :=
  ∑ i, u i • grad p (q.firstRep c b.iso i) x

private theorem three_ae {Y E : Type} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : First.V) (F : Fin 3 → Lp E 2 μ)
    (f : Fin 3 → Y → E) (h : ∀ i, (F i : Y → E) =ᵐ[μ] f i) :
    ((∑ i, u i • F i : Lp E 2 μ) : Y → E) =ᵐ[μ] fun x => ∑ i, u i • f i x := by
  let U (i : Fin 3) := u i • F i
  have one (i : Fin 3) : (U i : Y → E) =ᵐ[μ] fun x => u i • f i x := by
    filter_upwards [Lp.coeFn_smul (u i) (F i),h i] with x e k
    change (u i • F i : Lp E 2 μ) x = _
    rw [e,Pi.smul_apply,k]
  change ((∑ i, U i : Lp E 2 μ) : Y → E) =ᵐ[μ] _
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (U 0 + U 1) (U 2), Lp.coeFn_add (U 0) (U 1),
    one 0,one 1,one 2] with x e k h₀ h₁ h₂
  rw [e,Pi.add_apply,k,Pi.add_apply,h₀,h₁,h₂,Fin.sum_univ_three]

private theorem three_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : First.V) (v : Fin 3 → E) (r : ℝ)
    (h : ∀ i j, ⟪v i,v j⟫_ℝ = r * (if i = j then 1 else 0)) :
    ‖∑ i, u i • v i‖^2 = r * First.sq u := by
  rw [← real_inner_self_eq_norm_sq,Fin.sum_univ_three]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h]
  norm_num [First.sq,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  ring

section
variable (q : Realization ν p charts) (c : Tube.Centered p) (a : Patches q)
    (l : SixDisks q) (b : MirrorGerm p q.orbit.mirrors) (u : First.V)

theorem trialValue_ae :
    ((∑ i, u i • (q.scalar c b.iso i).field : Lp ℝ 2 (area ν)) : X → ℝ)
      =ᵐ[area ν] trialValue q c b u :=
  three_ae u (fun i => (q.scalar c b.iso i).field) (q.firstRep c b.iso)
    (q.firstRep_ae c b.iso)

theorem trialSlope_ae :
    ((∑ i, u i • a.firstT c b.iso i : Lp ℂ 2 (area ν)) : X → ℂ)
      =ᵐ[area ν] fun x => star (trialSlope q c b u x) := by
  apply (three_ae u (a.firstT c b.iso)
    (fun i x => star (grad p (q.firstRep c b.iso i) x)) (a.firstT_ae c b.iso)).trans
  filter_upwards with x
  simp only [trialSlope,star_sum,star_smul,star_trivial]

theorem trial_mean : (∫ x, trialValue q c b u x ∂area ν) = 0 := by
  have pos : 0 < q.res.lam 0 := by
    rw [q.first]
    linarith only [(q.enclosure c).1]
  have ne : withZero q.res.lam 0 ≠ q.res.lam 0 := pos.ne
  have e := Integration.pairing q.res.constant (trialValue_ae q c b u)
  rw [integral_const_mul,Fin.sum_univ_three] at e
  simp only [inner_add_right,real_inner_smul_right,q.support c b.iso _ 0 ne,
    mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

include l in
theorem trial_mass_sq : (∫ x, (trialValue q c b u x)^2 ∂area ν) = First.sq u := by
  have h := trialValue_ae q c b u
  have m := q.orthonormal c b.iso l.laws.t
  have e := three_sq u (fun i => (q.scalar c b.iso i).field) 1
    (fun i j => by rw [one_mul]; exact orthonormal_iff_ite.mp m i j)
  simp only [sq]
  rw [← Integration.pairing h h,real_inner_self_eq_norm_sq,e,one_mul]

include a l in
theorem trial_energy_sq :
    (∫ x, ‖trialSlope q c b u x‖^2 ∂area ν) = q.res.lam 0 * First.sq u := by
  rw [← three_sq u (a.firstT c b.iso) _ (a.gram c b l),
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [trialSlope_ae q c a b u] with x hx
  rw [real_inner_self_eq_norm_sq,hx,norm_star]

include l in
theorem trial_mass (hu : First.sq u = 1) :
    (∫ x, (trialValue q c b u x)^2 ∂area ν) = 1 :=
  (trial_mass_sq q c l b u).trans hu

include a l in
theorem trial_energy (hu : First.sq u = 1) :
    (∫ x, ‖trialSlope q c b u x‖^2 ∂area ν) = q.res.lam 0 := by
  rw [trial_energy_sq q c a l b u,hu,mul_one]

#print axioms trial_mean
#print axioms trial_mass
#print axioms trial_energy
end
end
end Bolza.Quasi.Surface
