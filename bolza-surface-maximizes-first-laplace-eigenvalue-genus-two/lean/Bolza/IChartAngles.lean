import IChartQuintic

/-! Forward algebraic coordinate germs are stable under independent
rotations of the disk frames. The angle itself need not be measurable. -/
namespace Bolza.Crossing
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

theorem Forward.turn {Y : Geo.Quintic} {p : Y.Curve → ℂ → Y.Curve}
    (h : Forward Y p) (a : Y.Curve → ℂ) :
    Forward Y (fun x z => p x (a x * z)) := by
  intro o
  let r := fun z => a o * z
  have b : r 0 = 0 := mul_zero _
  have A : AnalyticAt ℂ r 0 := by unfold r; fun_prop
  have T : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [b] using A.continuousAt.tendsto
  have C {f : ℂ → ℂ} (F : AnalyticAt ℂ f 0) : AnalyticAt ℂ (f ∘ r) 0 :=
    (show AnalyticAt ℂ f (r 0) by rwa [b]).comp A
  rcases h o with ⟨u,v,f,g,e,m⟩|⟨u,v,f,g,k,e,m⟩
  · exact Or.inl ⟨_,_,C f,C g,T.eventually e,T.eventually m⟩
  · exact Or.inr ⟨_,_,C f,C g,by rw [Function.comp_apply,b,k],T.eventually e,T.eventually m⟩

#print axioms Forward.turn
end
end Bolza.Crossing
