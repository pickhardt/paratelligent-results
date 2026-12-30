import SixteenSheets

/-! # Differentiating the sheet sum in local Fermi coordinates

A local lift provides smooth signed distances before taking absolute
values and discarding the sheets outside the tube. For an even profile
supported on the unit interval both operations leave the sum unchanged,
including at the axis and on the rim. Thus the sum is locally a fixed
finite sum of compositions of differentiable functions.
-/
namespace Bolza.Tube
open Filter Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {X : Type}

/-- Local first-order Fermi data, allowing the sheets to be reordered. -/
def LocalSheets (chart : X → ℂ → X) (l : X → List Sheet) : Prop :=
  ∀ x, ∃ d : Sheet → ℂ → ℝ,
    (∀ s ∈ l x, d s 0 = s.1 ∧ ContDiffAt ℝ 1 (d s) 0 ∧
      HasFDerivAt (d s) ((1/R) • innerSL ℝ s.2) 0) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), ((l (chart x z)).map Prod.fst).Perm
      (((l x).map (fun s => |d s z|)).filter (fun t => decide (t ≤ 1)))

variable {f : ℝ → ℝ}

private theorem even_abs (h : Profile f) (t : ℝ) : f |t| = f t := by
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p]
  · rw [abs_of_nonpos p,h.2.1]

private theorem sum_filtered (h : Profile f) (L : List Sheet) (d : Sheet → ℂ → ℝ)
    (z : ℂ) :
    ((((L.map (fun s => |d s z|)).filter (fun t => decide (t ≤ 1))).map f).sum) =
      (L.map (fun s => f (d s z))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons]
    by_cases h1 : |d a z| ≤ 1
    · rw [List.filter_cons_of_pos (p := fun t : ℝ => decide (t ≤ 1)) (a := |d a z|) (decide_eq_true h1),List.map_cons,List.sum_cons,
        even_abs h,ih]
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using h1),
        ih,h.2.2 _ (lt_of_not_ge h1),zero_add]

private theorem single_deriv (h : Profile f) {s : Sheet} {g : ℂ → ℝ}
    (eq : g 0 = s.1) (dg : HasFDerivAt g ((1/R) • innerSL ℝ s.2) 0) :
    HasFDerivAt (f ∘ g) (innerSL ℝ ((deriv f s.1 / R) • s.2)) 0 := by
  have df := (h.1.differentiable le_rfl (g 0)).hasDerivAt.hasFDerivAt
  convert df.comp 0 dg using 1
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,innerSL_apply,
    innerSL_apply,real_inner_smul_left,eq,smul_eq_mul,smul_eq_mul]
  ring

private theorem sum_differential (h : Profile f) (L : List Sheet) (d : Sheet → ℂ → ℝ)
    (hd : ∀ s ∈ L, d s 0 = s.1 ∧ ContDiffAt ℝ 1 (d s) 0 ∧
      HasFDerivAt (d s) ((1/R) • innerSL ℝ s.2) 0) :
    ContDiffAt ℝ 1 (fun z => (L.map (fun s => f (d s z))).sum) 0 ∧
    HasFDerivAt (fun z => (L.map (fun s => f (d s z))).sum)
      (innerSL ℝ (L.map (fun s => (deriv f s.1 / R) • s.2)).sum) 0 := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil,map_zero]
    exact ⟨contDiffAt_const,hasFDerivAt_const _ _⟩
  | cons a L ih =>
    obtain ⟨v,c,g⟩ := hd a List.mem_cons_self
    obtain ⟨u,w⟩ := ih (fun s hs => hd _ (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons,List.sum_cons,map_add]
    exact ⟨(h.1.contDiffAt.comp 0 c).add u,(single_deriv h (s := a) v g).add w⟩

theorem LocalSheets.cOne {chart : X → ℂ → X} {l : X → List Sheet}
    (a : LocalSheets chart l) {f : ℝ → ℝ} (h : Profile f) :
    COne chart (push l f) (gradient l f) := by
  intro x
  obtain ⟨d,hd,hp⟩ := a x
  have eq : (fun z => push l f (chart x z)) =ᶠ[𝓝 (0:ℂ)]
      fun z => ((l x).map (fun s => f (d s z))).sum := by
    filter_upwards [hp] with z hz
    refine Eq.trans ?_ (sum_filtered h (l x) d z)
    simpa only [push,List.map_map,Function.comp_def] using (hz.map f).sum_eq
  obtain ⟨c,g⟩ := sum_differential h _ d hd
  exact ⟨c.congr_of_eventuallyEq eq,g.congr_of_eventuallyEq eq⟩

#print axioms LocalSheets.cOne
end
end Bolza.Tube
