import ECurve

/-! The winding test follows from the length bound for non-null loops.
The proof uses a local section of the quotient at zero on the difference
between two nearby slices of a homotopy. Compactness of the parameter interval
gives a single section valid on the whole slice. -/

namespace Klein.Hexagonal.KleinMap
open Set Filter Topology
open scoped unitInterval
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

private theorem localCircle : IsLocalHomeomorph ((↑) : ℝ → Phase) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact AddCircle.isLocalHomeomorph_coe (1 : ℝ)

/-- Existence of a real lift with prescribed increment, also for open paths. -/
def Wind (f : I → Phase) (n : ℝ) : Prop :=
  ∃ u : I → ℝ, Continuous u ∧ (∀ t, f t = (u t : Phase)) ∧ changeOf u = n

private theorem wind_shift {f g : I → Phase} (u : I → ℝ) (hu : Continuous u)
    (e : u 1 = u 0) (d : ∀ t, g t - f t = (u t : Phase)) (n : ℝ) :
    Wind f n ↔ Wind g n := by
  constructor
  · rintro ⟨v, hv, ev, k⟩
    refine ⟨fun t => v t + u t, hv.add hu, fun t => ?_, ?_⟩
    · rw [AddCircle.coe_add, ← ev, ← d]
      abel
    · simp only [changeOf, e] at k ⊢
      linarith
  · rintro ⟨v, hv, ev, k⟩
    refine ⟨fun t => v t - u t, hv.sub hu, fun t => ?_, ?_⟩
    · rw [AddCircle.coe_sub, ← ev, ← d]
      abel
    · simp only [changeOf, e] at k ⊢
      linarith

private theorem clopen_end {P : I → Prop} (h0 : P 0) (cl : IsClopen {t | P t}) : P 1 := by
  change (0 : I) ∈ {t | P t} at h0
  change (1 : I) ∈ {t | P t}
  rcases isClopen_iff.mp cl with e | e
  · rw [e] at h0
    exact h0.elim
  · rw [e]
    exact mem_univ _

theorem wind_homotopy {x : Phase} {p q : Path x x} (H : p.Homotopy q)
    {n : ℝ} (hp : Wind p n) : Wind q n := by
  let P := fun t : I => Wind (fun s => H (t,s)) n
  have isnear (t : I) : ∀ᶠ r in 𝓝 t, P t ↔ P r := by
    obtain ⟨e, he, hq⟩ := localCircle (0 : ℝ)
    have e0 : (0 : Phase) ∈ e.target := by
      have e0' := e.map_source he
      rwa [← hq, AddCircle.coe_zero] at e0'
    let D := fun z : I × I => H z - H (t,z.2)
    have hD : Continuous D :=
      H.continuous.sub (H.continuous.comp (continuous_const.prodMk continuous_snd))
    have m : ∀ᶠ r in 𝓝 t, ∀ s ∈ (univ : Set I), D (r,s) ∈ e.target := by
      refine isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun r s => D (r,s) ∈ e.target) ?_
      intro s _
      exact hD.continuousAt.eventually (e.open_target.mem_nhds (by simpa [D] using e0))
    filter_upwards [m] with r hr
    have c : Continuous (fun s => D (r,s)) := hD.comp (continuous_const.prodMk continuous_id)
    apply wind_shift (fun s => e.symm (D (r,s))) _ _ _ n
    · exact e.continuousOn_symm.comp_continuous c (fun s => hr s (mem_univ _))
    · simp [D, Path.Homotopy.source, Path.Homotopy.target]
    · intro s
      change D (r,s) = _
      rw [hq]
      exact (e.right_inv (hr s (mem_univ _))).symm
  have cl : IsClopen {t | P t} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht => (isnear t).mono fun r hr h => ht (hr.mpr h)
    · exact isOpen_iff_mem_nhds.mpr fun t ht => (isnear t).mono fun r hr => hr.mp ht
  have hp0 : P 0 := by
    change Wind (Path.Homotopy.eval H 0) n
    rwa [Path.Homotopy.eval_zero]
  have hp1 := clopen_end hp0 cl
  change Wind (Path.Homotopy.eval H 1) n at hp1
  rwa [Path.Homotopy.eval_one] at hp1

theorem wind_const {x : Phase} {n : ℝ} (h : Wind (fun _ => x) n) : n = 0 := by
  obtain ⟨u, hu, eu, k⟩ := h
  have cl : IsClopen {t | u t = u 0} := by
    refine ⟨isClosed_eq hu continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    obtain ⟨U, ho, h0, inj⟩ := localCircle.isLocallyInjective (u 0)
    change u t = u 0 at ht
    have ut : u t ∈ U := ht.symm ▸ h0
    exact (hu.continuousAt.eventually (ho.mem_nhds ut)).mono fun s hs =>
      inj hs h0 ((eu s).symm.trans (eu 0))
  have e := clopen_end (P := fun t => u t = u 0) rfl cl
  rw [← k, changeOf, e, sub_self]

variable {Y : Type} [MetricSpace Y]

theorem wind_trans {F : Y → Phase} {x y z : Y} {a : Path x y} {b : Path y z}
    {m n : ℝ} (ha : Wind (fun t => F (a t)) m) (hb : Wind (fun t => F (b t)) n) :
    Wind (fun t => F ((a.trans b) t)) (m+n) := by
  obtain ⟨u, cu, eu, hu⟩ := ha
  obtain ⟨v, cv, ev, hv⟩ := hb
  let l : Path (u 0) (u 1) := ⟨⟨u, cu⟩, rfl, rfl⟩
  let r : Path (u 1) (v 1 + (u 1-v 0)) :=
    ⟨⟨fun t => v t + (u 1-v 0), cv.add continuous_const⟩, by dsimp; ring, rfl⟩
  dsimp only at eu ev
  have g : (↑(u 1) : Phase) = ↑(v 0) := by rw [← eu, ← ev, a.target, b.source]
  have er (t : I) : F (b t) = (r t : Phase) := by
    change F (b t) = (↑(v t + (u 1-v 0)) : Phase)
    rw [AddCircle.coe_add, AddCircle.coe_sub, g, sub_self, add_zero, ev]
  refine ⟨l.trans r, (l.trans r).continuous, fun t => ?_, ?_⟩
  · dsimp only
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact eu _
    · exact er _
  · rw [changeOf, Path.target, Path.source]
    unfold changeOf at hu hv
    linarith

def Strand.toPath {y : Y} (a : Strand Y) (h : a.run 1 = y) : Path (a.run 0) y :=
  ⟨⟨a.run, a.cont⟩, rfl, h⟩

def loop₃ (a b c : Strand Y) (e : a.run 1 = b.run 0) (f : b.run 1 = c.run 0)
    (g : c.run 1 = a.run 0) : Path (a.run 0) (a.run 0) :=
  ((a.toPath e).trans (b.toPath f)).trans (c.toPath g)

theorem winding_not_null (a b c : Strand Y) (e : a.run 1 = b.run 0)
    (f : b.run 1 = c.run 0) (g : c.run 1 = a.run 0)
    (F : Y → Phase) (hF : Continuous F) (u v w : I → ℝ)
    (hu : Lifts F a u) (hv : Lifts F b v) (hw : Lifts F c w)
    (k : changeOf u + changeOf v + changeOf w ≠ 0) :
    ¬ (loop₃ a b c e f g).Homotopic (.refl _) := by
  intro h
  obtain ⟨H⟩ := h.map (⟨F, hF⟩ : C(Y, Phase))
  have ha : Wind (fun t => F (a.toPath e t)) (changeOf u) := ⟨u, hu.1, hu.2, rfl⟩
  have hb : Wind (fun t => F (b.toPath f t)) (changeOf v) := ⟨v, hv.1, hv.2, rfl⟩
  have hc : Wind (fun t => F (c.toPath g t)) (changeOf w) := ⟨w, hw.1, hw.2, rfl⟩
  have hloop := wind_trans (wind_trans ha hb) hc
  exact k (wind_const (x := F (a.run 0)) (wind_homotopy H hloop))

def NonNullBound (Y : Type) [MetricSpace Y] (L : ℝ) : Prop :=
  ∀ (a b c : Strand Y) (e : a.run 1 = b.run 0) (f : b.run 1 = c.run 0)
    (g : c.run 1 = a.run 0), ¬ (loop₃ a b c e f g).Homotopic (.refl _) →
      L ≤ a.cost + b.cost + c.cost

theorem NonNullBound.winding {L : ℝ} (h : NonNullBound Y L) : WindingBound Y L := by
  intro a b c e f g F hF u v w hu hv hw k
  exact h a b c e f g (winding_not_null a b c e f g F hF u v w hu hv hw
    (by rw [k]; exact one_ne_zero))

end
end Klein.Hexagonal.KleinMap
