import EVariation

/-! Concatenate strands with prescribed lift increments while tracking their
metric length. This allows the three active strands in a winding test to be
separated by connecting paths on which the phase is constant. -/

namespace Klein.Hexagonal.KleinMap
open Set
open scoped unitInterval
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

variable {Y : Type} [MetricSpace Y]

/-- A path with a length budget and a prescribed lift increment. -/
structure WindPath (F : Y → Phase) (x y : Y) (cost inc : ℝ) where
  path : Path x y
  nonneg : 0 ≤ cost
  variation : eVariationOn path univ ≤ ENNReal.ofReal cost
  wind : Wind (fun t => F (path t)) inc

variable {F : Y → Phase} {x y z : Y} {m n r s : ℝ}

def Lifts.windPath {a : Strand Y} {u : I → ℝ} (h : Lifts F a u) (e : a.run 1 = y) :
    WindPath F (a.run 0) y a.cost (changeOf u) :=
  ⟨a.toPath e, a.nonneg, a.variation_le e, u, h.1, h.2, rfl⟩

def WindPath.trans (p : WindPath F x y m r) (q : WindPath F y z n s) :
    WindPath F x z (m+n) (r+s) where
  path := p.path.trans q.path
  nonneg := add_nonneg p.nonneg q.nonneg
  variation := by
    rw [ENNReal.ofReal_add p.nonneg q.nonneg]
    exact (variation_trans_le _ _).trans (add_le_add p.variation q.variation)
  wind := wind_trans p.wind q.wind

theorem WindPath.lower {L : ℝ} (p : WindPath F x x m r)
    (S : SystolicBound Y L) (hF : Continuous F) (k : r ≠ 0) : L ≤ m := by
  have essential : ¬ p.path.Homotopic (.refl x) := by
    intro h
    obtain ⟨H⟩ := h.map (⟨F, hF⟩ : C(Y, Phase))
    exact k (wind_const (x := F x) (wind_homotopy H p.wind))
  exact (ENNReal.ofReal_le_ofReal_iff p.nonneg).mp ((S x p.path essential).trans p.variation)

theorem six_lower {L : ℝ} (S : SystolicBound Y L) (a b c d e f : Strand Y)
    (ab : a.run 1 = b.run 0) (bc : b.run 1 = c.run 0) (cd : c.run 1 = d.run 0)
    (de : d.run 1 = e.run 0) (ef : e.run 1 = f.run 0) (fa : f.run 1 = a.run 0)
    (F : Y → Phase) (hF : Continuous F) (u v w : I → ℝ)
    (ha : Lifts F a u) (hb : Lifts F b (fun _ => 0)) (hc : Lifts F c v)
    (hd : Lifts F d (fun _ => 0)) (he : Lifts F e w) (hf : Lifts F f (fun _ => 0))
    (H : changeOf u + changeOf v + changeOf w = 1) :
    L ≤ a.cost + b.cost + c.cost + d.cost + e.cost + f.cost := by
  let p := (ha.windPath ab).trans (hb.windPath bc)
  let q := (p.trans (hc.windPath cd)).trans (hd.windPath de)
  let r := (q.trans (he.windPath ef)).trans (hf.windPath fa)
  apply r.lower S hF
  have zero : changeOf (fun _ => 0) = 0 := sub_self _
  simpa only [zero, add_zero, H] using (one_ne_zero : (1 : ℝ) ≠ 0)

end
end Klein.Hexagonal.KleinMap
