import LCHandle

/-! # Three boundary circuits from the six marked intervals -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Darts
variable {a : Cycles l} {i j k : ℕ} {m : Marks a i j k}
  {torus : ℕ → ℕ → ℕ → Prop}

theorem Thickening.triple (b : Thickening m torus) :
    Nonempty (Triple (Half.polygons a) (a.chart i j) torus i j k) := by
  let f := b.faces
  let p := f.p
  obtain ⟨d,hd⟩ : ∃ d, success p d := Darts.trace p.code
  obtain ⟨r,s,t,ranges,pr,ps⟩ := m.triWidth p.code d
  have left := f.clockwise d (p.T d false) rfl hd.1
  have right := f.clockwise d (p.T d true) rfl hd.2.1
  change ((p.T d false).map m.width).sum = _ at pr
  change ((p.T d true).map m.width).sum = _ at ps
  rw [pr,f.p.triTurn] at left
  rw [ps,f.p.triTurn,f.p.classes] at right
  refine ⟨⟨r,s,t,ranges,p.mean,p.nonneg,p.hom (p.T d false),left.triangle,right.triangle,
    ?_,?_,?_⟩⟩
  · intro e h
    obtain ⟨u⟩ := b.fill d hd e h
    exact u.handle
  · intro e
    rcases e with h|h
    · exact (f.develop _ _ rfl hd.1 h).map (fun z => z.line m.side m.apex)
    · exact (f.develop _ _ rfl hd.2.1 h).map (fun z => z.line m.side m.apex)
  · intro u v l₁ l₂
    change f.idx (p.T d false) = some u at l₁
    change f.idx (p.T d true) = some v at l₂
    have ess : ∀ x, f.idx (p.T d x) ≠ none := by
      intro x
      cases x
      · rw [l₁];simp
      · rw [l₂];simp
    obtain ⟨z,hz⟩ := f.six d ess hd.2.2
    refine ⟨z,fun h => ?_⟩
    obtain ⟨q⟩ := b.remaining _ hd (hz h) _ _ l₁ l₂
    exact q.separate
#print axioms Thickening.triple
end Darts

end Lifted
end
end Klein.Primitive
