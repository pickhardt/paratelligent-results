import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-! # Continuation of local potentials along a radius

The potentials themselves need no regularity. Only their differences
on overlaps matter. A lift along a segment is defined on the whole real
line but its germ is prescribed only at points of the closed segment.
This lets us continue across the joining point without a limit argument.
-/
namespace Bolza.Geo.DiskGlue
open Filter Topology Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def Match (F : ℂ → ℂ → ℂ) (E : ℂ → ℂ) (p : ℂ) : Prop :=
  ∃ a : ℂ, ∀ᶠ z in 𝓝 p, E z = F p z + a

def AtRay (F : ℂ → ℂ → ℂ) (y : ℂ) (f : ℝ → ℂ) (r : ℝ) : Prop :=
  ∃ c : ℂ, ∀ᶠ u in 𝓝 r, f u = F (r • y) (u • y) + c

def Lift (F : ℂ → ℂ → ℂ) (y : ℂ) (t : ℝ) (f : ℝ → ℂ) : Prop :=
  f 0 = 0 ∧ ∀ r ∈ Icc (0:ℝ) t, AtRay F y f r

/-- The endpoint transition constant is independent of the nearby radius. -/
def Good (F : ℂ → ℂ → ℂ) (x : ℂ) (t : ℝ) : Prop :=
  ∃ a : ℂ, ∀ᶠ y in 𝓝 x, ∃ f : ℝ → ℂ, Lift F y t f ∧ f t = F (t • x) (t • y) + a

variable {F : ℂ → ℂ → ℂ} {x y : ℂ} {E : ℂ → ℂ} {s t : ℝ} {f g : ℝ → ℂ}

theorem Lift.unique (h : Lift F y 1 f) (k : Lift F y 1 g) : f 1 = g 1 := by
  let P (u v : ℝ) := f u - g u = f v - g v
  have near (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] r, P r u := by
    obtain ⟨a,ha⟩ := h.2 r hr
    obtain ⟨b,hb⟩ := k.2 r hr
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [ha,hb] with u hu ku
    unfold P
    rw [hu,ku,ha.self_of_nhds,hb.self_of_nhds]
    ring
  have e : P 0 1 := isPreconnected_Icc.induction₂ P near
    (fun _ _ _ _ _ _ e₁ e₂ => Eq.trans e₁ e₂) (fun _ _ _ _ e₁ => Eq.symm e₁)
    ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  unfold P at e
  rw [h.1,k.1,sub_self] at e
  exact sub_eq_zero.mp e.symm

theorem start (F : ℂ → ℂ → ℂ) (x : ℂ) : Good F x 0 := by
  refine ⟨-F 0 0,Eventually.of_forall fun y => ?_⟩
  refine ⟨fun u => F 0 (u • y) + -F 0 0,⟨by simp,?_⟩,by simp⟩
  intro r hr
  have e : r = 0 := le_antisymm hr.2 hr.1
  subst r
  refine ⟨-F 0 0,Eventually.of_forall fun u => ?_⟩
  simp

private theorem ray_tendsto (y : ℂ) (r : ℝ) :
    Tendsto (fun u : ℝ => u • y) (𝓝 r) (𝓝 (r • y)) :=
  (continuous_id.smul (continuous_const (y:=y))).tendsto r

theorem Lift.extend (hs : 0 ≤ s) (st : s ≤ t)
    (h : Lift F y s f) (m : ∀ r ∈ Icc s t, Match F E (r • y)) :
    ∃ g : ℝ → ℂ, Lift F y t g ∧ g t = E (t • y) + (f s - E (s • y)) := by
  let d := f s - E (s • y)
  let g (u : ℝ) := if u ≤ s then f u else E (u • y) + d
  have e : E (s • y) + d = f s := by unfold d; ring
  have atEnd : g t = E (t • y) + d := by
    unfold g
    split
    · next h => rw [le_antisymm h st, e]
    · rfl
  refine ⟨g,⟨?_,?_⟩,atEnd⟩
  · simpa only [g,if_pos hs] using h.1
  intro r hr
  by_cases rs : r < s
  · obtain ⟨c,hc⟩ := h.2 r ⟨hr.1,rs.le⟩
    refine ⟨c,?_⟩
    filter_upwards [hc,gt_mem_nhds rs] with u hu us
    simpa only [g, if_pos (le_of_lt us)] using hu
  have sr := le_of_not_gt rs
  obtain ⟨b,hb⟩ := m r ⟨sr,hr.2⟩
  refine ⟨b+d,?_⟩
  have ku := (ray_tendsto y r).eventually hb
  rcases sr.eq_or_lt with eq | lt
  · subst r
    obtain ⟨a,ha⟩ := h.2 s ⟨hs,le_rfl⟩
    have ad : a = b + d := by
      unfold d
      rw [ha.self_of_nhds,hb.self_of_nhds]
      ring
    filter_upwards [ha,ku] with u hu qu
    change E (u • y) = _ at qu
    unfold g
    split
    · rw [hu,ad]
    · rw [qu,add_assoc]
  · filter_upwards [ku,lt_mem_nhds lt] with u qu us
    change E (u • y) = _ at qu
    simp only [g, if_neg (not_le_of_gt us),qu,add_assoc]

theorem Good.extend (hs : 0 ≤ s) (st : s ≤ t) (h : Good F x s)
    (m : ∀ᶠ y in 𝓝 x, ∀ r ∈ Icc s t, Match F E (r • y)) : Good F x t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := m.self_of_nhds s ⟨le_rfl,st⟩
  obtain ⟨c,hc⟩ := m.self_of_nhds t ⟨st,le_rfl⟩
  have tend (r : ℝ) : Tendsto (fun y : ℂ => r • y) (𝓝 x) (𝓝 (r • x)) :=
    (continuous_const.smul continuous_id).tendsto x
  refine ⟨c + (a - b),?_⟩
  filter_upwards [ha,m,(tend s).eventually hb,(tend t).eventually hc] with y hy my bys cyt
  obtain ⟨f,hf,fs⟩ := hy
  obtain ⟨g,hg,gt⟩ := hf.extend hs st my
  refine ⟨g,hg,?_⟩
  change E (s • y) = _ at bys
  change E (t • y) = _ at cyt
  rw [gt,fs,bys,cyt]
  ring

#print axioms Lift.unique
#print axioms Good.extend
end
end Bolza.Geo.DiskGlue
