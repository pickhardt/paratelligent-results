import IChartUnivalent

/-! # The regular chart from the forward disk

Away from a branch the ordinate stays near a nonzero number.
Two nearby points over the same abscissa have equal ordinates,
so the abscissa alone is a univalent analytic parameter.
-/
namespace Bolza.Crossing.Parameter
open Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {Y : Type} {p : ℂ → Y} {L : ℂ × ℂ → Y} {u v P : ℂ → ℂ} {S : Set ℂ}

theorem ordinary (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn p S) (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (e : ∀ᶠ w in 𝓝 (0:ℂ), v w ^ 2 = P (u w))
    (m : ∀ᶠ w in 𝓝 (0:ℂ), p w = L (u w,v w))
    {a b : ℂ} (ua : u 0 = a) (vb : v 0 = b) (n : b ≠ 0) :
    ∃ Z y : ℂ → ℂ, AnalyticAt ℂ Z a ∧ Z a = 0 ∧ deriv Z a ≠ 0 ∧
      AnalyticAt ℂ y a ∧ y a = b ∧ (∀ᶠ q in 𝓝 a, y q^2 = P q) ∧
      ∀ᶠ q in 𝓝 a, p (Z q) = L (q, y q) := by
  have c : ContinuousAt (fun r : ℂ × ℂ => v r.1 + v r.2) (0,0) :=
    (hv.continuousAt.comp_of_eq continuousAt_fst rfl).add (hv.continuousAt.comp_of_eq continuousAt_snd rfl)
  have nn : v 0 + v 0 ≠ 0 := by rw [vb,← two_mul]; exact mul_ne_zero two_ne_zero n
  obtain ⟨A,aa,B,bb,k⟩ := mem_nhds_prod_iff.mp (c.eventually_ne nn)
  let T := {w | w ∈ S ∧ w ∈ A ∧ w ∈ B ∧ v w^2 = P (u w) ∧ p w = L (u w,v w)}
  have mem : T ∈ 𝓝 (0:ℂ) := inter_mem h (inter_mem aa (inter_mem bb (inter_mem e m)))
  have one : InjOn u T := by
    rintro w ⟨r,i,_,s,l⟩ W ⟨R,_,j,S',L'⟩ eq
    have nz : v w + v W ≠ 0 := k (show (w,W) ∈ A ×ˢ B from ⟨i,j⟩)
    have veq : v w = v W := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (v w + v W) * (v w - v W) = 0 by rw [← sq_sub_sq,s,S',eq,sub_self])).resolve_left nz)
    apply inj r R
    rw [l,L',eq,veq]
  obtain ⟨Z,hol,z,nz,left⟩ := inverse hu mem one
  rw [ua] at hol z nz left
  have tend : Tendsto Z (𝓝 a) (𝓝 0) := z ▸ hol.continuousAt.tendsto
  refine ⟨Z,v ∘ Z,hol,z,nz,(show AnalyticAt ℂ v (Z a) by rwa [z]).comp hol,?_,?_,?_⟩
  · rw [Function.comp_apply,z,vb]
  · filter_upwards [tend.eventually e,left] with w k l
    rw [Function.comp_apply,k,l]
  · filter_upwards [tend.eventually m,left] with w k l
    rw [Function.comp_apply,k,l]

#print axioms ordinary
end
end Bolza.Crossing.Parameter
