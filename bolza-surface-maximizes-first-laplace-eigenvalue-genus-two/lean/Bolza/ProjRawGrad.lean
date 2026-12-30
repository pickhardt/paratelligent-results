import ProjRawMeas
import ProjAuxGrad

/-! # The normalized polynomial gradient from the scalar pieces

For almost every point, one central polynomial gives the raw scalar germ
and participates in the glued germ. The estimate for the change in slope
shows that the raw gradient is square-integrable. The same local
identification supplies the gradient used in the gluing estimate.
-/
namespace Bolza.Quasi.Surface.Join
open Lens MeasureTheory Radial Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}
    {t : Family} {d : ℕ} (a : Join μ p t d)

/-- The central and glued formulas hold on a neighborhood in the same chart. -/
def Regular (i : Fin d) : Prop :=
  Measurable (a.raw i) ∧ ∀ᵐ x ∂μ, ∃ q : Pieces t,
    (chart p (a.raw i) x =ᶠ[𝓝 0] q.P) ∧
    (chart p (a.f i) x =ᶠ[𝓝 0] fun z => q.num z / q.den z)

theorem raw_smooth (i : Fin d) (reg : a.Regular i) :
    ∀ᵐ x ∂μ, ContDiffAt ℝ 2 (chart p (a.raw i) x) 0 := by
  filter_upwards [reg.2] with x hx
  obtain ⟨q,e,_⟩ := hx
  exact q.p.congr_of_eventuallyEq e

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ]
    (s : Resolution μ p) (i : Fin d)
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => p x z) (reg : a.Regular i) (N : ℝ)

include s hp reg in
theorem raw_grad_mem : MemLp (fun x => star (grad p (a.raw i) x)) 2 μ := by
  have hm := chart_grad_ae reg.1 hp
    ((a.raw_smooth i reg).mono fun _ h => h.differentiableAt (by norm_num))
  have hg := a.grad_mem s i (s.calculus.grad_star_ae_local hp (a.smooth i))
  let G := fun x => star (grad p (a.f i) x)
  let H := fun x => star (grad p (a.raw i) x)
  have diff : MemLp (G - H) 2 μ := by
    apply MemLp.of_bound (hg.1.sub hm) (100*0.00000000001 + 0.0000000006)
    filter_upwards [reg.2] with x hx
    obtain ⟨q,r,g⟩ := hx
    simp only [Pi.sub_apply,G,H,grad,chartJet_congr r]
    exact q.slope_bound g
  have m : MemLp (G - (G - H)) 2 μ := hg.sub diff
  rw [sub_sub_cancel] at m
  exact m

def rawGrad : Lp ℂ 2 μ :=
  ((a.raw_grad_mem s i hp reg).const_smul N⁻¹).toLp _

theorem rawGrad_ae :
    (a.rawGrad s i hp reg N : X → ℂ) =ᵐ[μ]
      fun x => N⁻¹ • star (grad p (a.raw i) x) :=
  MemLp.coeFn_toLp _

theorem pieceGradient (centered : ∀ x, p x 0 = x) (hN : 0 < N) :
    a.PieceGradient i N (a.rawGrad s i hp reg N) := by
  filter_upwards [reg.2,a.rawGrad_ae s i hp reg N] with x hx h
  obtain ⟨q,r,g⟩ := hx
  refine ⟨q,?_,g,?_⟩
  · simpa only [chart,Tube.scaled,zero_div,centered] using r.eq_of_nhds
  · rw [h,smul_inv_smul₀ hN.ne',grad,chartJet_congr r]

#print axioms raw_grad_mem
#print axioms rawGrad_ae
#print axioms pieceGradient
end
end Bolza.Quasi.Surface.Join
