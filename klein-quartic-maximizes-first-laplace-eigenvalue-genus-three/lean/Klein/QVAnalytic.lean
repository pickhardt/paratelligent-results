import QVSheet
import QVFourier

/-! Analyticity of a Fourier moment in the base parameter. A local
seventh root suffices. The Fourier sum is unchanged by permuting the sheets. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open Finset
namespace CyclicCover

theorem branch (u : ℂ) (a : u ≠ 0) (b : u+1 ≠ 0) :
    ∃ y z : ℂ → ℂ, Hol y ∧ Hol z ∧ ∀ᶠ t in 𝓝 (0:ℂ), Sheet (u+t) (y t) (z t) := by
  have uH : Hol (fun t => u + t) := analyticAt_const.fun_add analyticAt_id
  have hu : u+(0:ℂ) ≠ 0 := by simpa
  have hv : u+(0:ℂ)+1 ≠ 0 := by simpa
  have h : Hol (fun t => rhs (u+t)) :=
    analyticAt_const.fun_div ((uH.fun_pow 2).fun_mul (uH.fun_add analyticAt_const))
      (mul_ne_zero (pow_ne_zero _ hu) hv)
  have nr := (sheet a b).first
  have ne : _root_.deriv (fun t : ℂ => (root u + t)^7) 0 ≠ 0 := by
    rw [(((hasDerivAt_id' (0:ℂ)).const_add (root u)).pow 7).deriv]
    simp [nr]
  obtain ⟨v,dv,o,ev⟩ := ArcLift.solve ((analyticAt_const.fun_add analyticAt_id).fun_pow 7)
    h (by simp [(sheet a b).e]) ne
  have hy := (analyticAt_const (v:=root u)).fun_add dv
  have ny : root u + v 0 ≠ 0 := by rw [o,add_zero];exact nr
  refine ⟨_,fun t => third (u+t) (root u + v t),hy,?_,?_⟩
  · exact analyticAt_const.fun_div ((hy.fun_pow 2).fun_mul uH)
      (mul_ne_zero (pow_ne_zero _ ny) hu)
  · filter_upwards [uH.continuousAt.eventually_ne hu,
      (uH.fun_add (analyticAt_const (v:=(1:ℂ)))).continuousAt.eventually_ne hv,ev] with t x y e
    exact ⟨x,y,e,rfl⟩

theorem term (H : Triple → ℂ) (s : ConeSection Cone 2 H)
    (j : Fin 7) (y z : ℂ → ℂ) (hy : Hol y) (hz : Hol z)
    (ny : y 0 ≠ 0) (nz : z 0 ≠ 0) (hc : ∀ᶠ t in 𝓝 (0:ℂ), Cone ![1,y t,z t]) :
    Hol (fun t => H ![1,y t,z t] / mon j (y t) (z t)) := by
  have hn := s.hol (fun t => ![1,y t,z t]) (by
    intro i; fin_cases i
    · exact analyticAt_const
    · exact hy
    · exact hz) hc
  apply hn.fun_div
  · fin_cases j <;> simp [mon] <;>
      first | exact hy | exact hz | exact analyticAt_const | exact hy.fun_pow 2 |
        exact hy.fun_mul hz | exact hz.fun_pow 2 | exact hz.fun_div hy ny
  · fin_cases j <;> simp [mon,ny,nz]

theorem moment_hol (H : Triple → ℂ) (s : ConeSection Cone 2 H)
    (w : ℂ) (hw : w^7=1) (ne : w ≠ 1) (j : Fin 7) (u : ℂ) (a : u ≠ 0) (b : u+1 ≠ 0) :
    Hol (fun t => moment H w j (root (u+t)) (third (u+t) (root (u+t)))) := by
  obtain ⟨y,z,hy,hz,h⟩ := branch u a b
  have h' : Hol (fun t => moment H w j (y t) (z t)) := by
    unfold moment Hol
    apply Finset.analyticAt_sum
    intro k _
    have wk : (w^k.val)^7 = 1 := by rw [←pow_mul,mul_comm,pow_mul,hw,one_pow]
    have r := h.self_of_nhds.rotate wk
    exact term H s j _ _ (analyticAt_const.fun_mul hy) (analyticAt_const.fun_mul hz)
      r.first r.last (h.mono (fun _ x => (x.rotate wk).lies))
  refine h'.congr ?_
  filter_upwards [h] with t ht
  have e := sheet ht.a ht.b
  exact moment_same H w hw ne j _ _ _ _ ht.first ht.last
    (e.e.trans ht.e.symm) (e.weighs.trans ht.weighs.symm)
end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
