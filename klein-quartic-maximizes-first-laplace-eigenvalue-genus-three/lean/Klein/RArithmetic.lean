import RTrace
import RBox

/-! A short trace is confined to a small integer box by its three real
embeddings. Two congruences then leave only seven triples. The only
admissible triple gives the trace -(2 + 3e + e²). -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

private theorem residue_box {a b c : ℤ}
    (ha : |a| ≤ 3) (hb : |b| ≤ 4) (hc : |c| ≤ 2)
    (m : 7 ∣ (a+2*b+4*c-2)) (n : 7 ∣ (b+4*c)) :
    (a = -2 ∧ b = -3 ∧ c = -1) ∨ (a = -2 ∧ b = 4 ∧ c = -1) ∨
    (a = -1 ∧ b = -4 ∧ c = 1) ∨ (a = -1 ∧ b = 3 ∧ c = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = -2) ∨ (a = 2 ∧ b = 0 ∧ c = 0) ∨
    (a = 3 ∧ b = -1 ∧ c = 2) := by
  rw [abs_le] at ha hb hc
  obtain ⟨cl,cu⟩ := hc
  obtain ⟨bl,bu⟩ := hb
  interval_cases c <;> interval_cases b <;> norm_num at n ⊢ <;> omega

private theorem exclude_short {e u v : ℝ}
    (hv : -1.803 ≤ v ∧ v ≤ -1.801)
    {a b c : ℤ}
    (pe : |(a:ℝ)+b*e+c*e^2| < 2+3*e+e^2)
    (pv : |(a:ℝ)+b*v+c*v^2| ≤ 2)
    (pu : |(a:ℝ)+b*u+c*u^2| < 2)
    (m : 7 ∣ (a+2*b+4*c-2)) (n : 7 ∣ (b+4*c))
    (box : |a| ≤ 3 ∧ |b| ≤ 4 ∧ |c| ≤ 2) : False := by
  have vsq : (1.801:ℝ)^2 ≤ v^2 := by
    have h : 1.801 ≤ -v := by linarith only [hv.2]
    simpa only [neg_sq] using pow_le_pow_left₀ (by norm_num) h 2
  have vsq' : v^2 ≤ (1.803:ℝ)^2 := by
    have h : -v ≤ 1.803 := by linarith only [hv.1]
    simpa only [neg_sq] using pow_le_pow_left₀ (by linarith only [hv.2]) h 2
  rw [abs_lt] at pe
  rw [abs_le] at pv
  rcases residue_box box.1 box.2.1 box.2.2 m n with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · norm_num at pe
  · norm_num at pv
    linarith only [pv,hv.2,vsq]
  · norm_num at pv
    linarith only [pv,hv.2,vsq]
  · norm_num at pv
    linarith only [pv,hv.2,vsq']
  · norm_num at pv
    linarith only [pv,hv.2,vsq]
  · norm_num at pu
  · norm_num at pv
    linarith only [pv,hv.2,vsq]

theorem sharp_trace {e u v : ℝ}
    (he : 1.246 ≤ e ∧ e ≤ 1.248)
    (hu : -0.446 ≤ u ∧ u ≤ -0.444) (hv : -1.803 ≤ v ∧ v ≤ -1.801)
    {a b c : ℤ}
    (pu : |(a:ℝ)+b*u+c*u^2| < 2) (pv : |(a:ℝ)+b*v+c*v^2| ≤ 2)
    (m : 7 ∣ (a+2*b+4*c-2)) (n : 7 ∣ (b+4*c)) :
    (2+3*e+e^2)^2/4 ≤ ((a:ℝ)+b*e+c*e^2)^2/4 := by
  have ep : 0 ≤ e := by linarith only [he.1]
  have bound : 2+3*e+e^2 ≤ 7.31 := by
    linarith only [he.2,pow_le_pow_left₀ ep he.2 2]
  have low : 2+3*e+e^2 ≤ |(a:ℝ)+b*e+c*e^2| := by
    by_contra! pe
    exact exclude_short hv pe pv pu m n
      (short_box he hu hv a b c (pe.le.trans bound) pu.le pv)
  have w := pow_le_pow_left₀ (by positivity) low 2
  rw [sq_abs] at w
  exact div_le_div_of_nonneg_right w (by norm_num)

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

def Arithmetic : Prop :=
  ∃ e u v : ℝ, (1.246 ≤ e ∧ e ≤ 1.248) ∧
    (-0.446 ≤ u ∧ u ≤ -0.444) ∧ (-1.803 ≤ v ∧ v ≤ -1.801) ∧
    ∀ f ∈ r.cover.deck, (f.origin ≠ 0 ∨ f.phase ≠ 1) →
      ∃ a b c : ℤ, f.halfTraceSq = ((a:ℝ)+b*e+c*e^2)^2/4 ∧
        |(a:ℝ)+b*u+c*u^2| < 2 ∧ |(a:ℝ)+b*v+c*v^2| ≤ 2 ∧
        7 ∣ (a+2*b+4*c-2) ∧ 7 ∣ (b+4*c)

theorem trace_of_arithmetic (h : r.Arithmetic) : r.TraceBound := by
  obtain ⟨e,u,v,he,hu,hv,H⟩ := h
  intro f hf nontrivial
  obtain ⟨a,b,c,t,pu,pv,m,n⟩ := H f hf nontrivial
  rw [t]
  refine le_trans ?_ (sharp_trace he hu hv pu pv m n)
  have esq : (1.246:ℝ)^2 ≤ e^2 := pow_le_pow_left₀ (by norm_num) he.1 _
  have lo : 7.29 ≤ 2+3*e+e^2 := by linarith only [he.1,esq]
  linarith only [pow_le_pow_left₀ (by norm_num) lo 2]

#print axioms trace_of_arithmetic
end Layout
end
end Klein.Stability.Tiles.Triangulation
