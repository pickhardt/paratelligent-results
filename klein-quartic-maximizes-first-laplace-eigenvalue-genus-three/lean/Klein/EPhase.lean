import ECurve
import DSheets
import DTiling
import Mathlib.Topology.UrysohnsLemma

namespace Klein.Hexagonal.KleinMap
open Set Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

/-- Both banks of a cuff land in the same embedded circle. -/
private theorem rim_mem_circle (p : Marking) (w : Fin 4) (k : Fin 3) (b : Bool)
    {s : ℝ} (hs : s ∈ Icc 0 (width p (edgeAt w k))) :
    place p w b (rim k (width p (edgeAt w k)) s) ∈
      range (cuffCircle p (edgeAt w k) true) := by
  have labels : ∀ u : Fin 4, ∀ j : Fin 3, ∃ e, terminal (edgeAt u j) e = (u,j) := by
    decide
  obtain ⟨e,he⟩ := labels w k
  have h : range (cuffCircle p (edgeAt w k) true) = range (cuffCircle p (edgeAt w k) e) := by
    cases e
    · exact cuffCircle_same_image _ _
    · rfl
  rw [h]
  refine ⟨(signed b s : ℝ),?_⟩
  rw [cuffCircle_signed p _ e b hs, cuffBank, he]
  rfl

/-- On a given pair of pants, separate one boundary circle from the other two. -/
private theorem cuff_separator (p : Marking) (v : Fin 4) (j : Fin 3) :
    ∃ g : Glued p → ℝ, Continuous g ∧ ∀ (k : Fin 3) (b : Bool) (s : ℝ),
      s ∈ Icc 0 (width p (edgeAt v k)) →
      g (place p v b (rim k (width p (edgeAt v k)) s)) = if k = j then 1 else 0 := by
  let A := fun k => range (cuffCircle p (edgeAt v k) true)
  let B := ⋃ k : {i : Fin 3 // i ≠ j}, A k.val
  have hA (k) : IsClosed (A k) := (cuffCircle_embedding _ _ _).isClosed_range
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun k => hA k.val)
  have hd : Disjoint B (A j) := by
    have inj : ∀ u : Fin 4, ∀ k l, edgeAt u k = edgeAt u l → k = l := by decide
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (cuffCircle_disjoint p (edgeAt v k.val) true true
      (show edgeAt v k.val ≠ edgeAt v j from fun e => k.property (inj v _ _ e))) hk hy
  obtain ⟨g,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hB (hA j) hd
  refine ⟨g,g.continuous,?_⟩
  intro k b s hs
  have hm : place p v b (rim k (width p (edgeAt v k)) s) ∈ A k :=
    rim_mem_circle p v k b hs
  split
  · next h => subst k; exact h₁ hm
  · next h => exact h₀ (mem_iUnion.mpr ⟨⟨k,h⟩,hm⟩)

private def raw_phase (p : Marking) (f : Fin 4 → Glued p → ℝ) (z : Raw) : Phase :=
  (f z.1 ((net p).point z) : Phase)

private theorem raw_phase_cont (p : Marking) (f : Fin 4 → Glued p → ℝ)
    (hf : ∀ v, Continuous (f v)) : Continuous (raw_phase p f) := by
  have hr : Continuous (net p).point := (actualTiling p).raw_cont
  apply continuous_iff_continuousAt.mpr
  rintro ⟨w,b,x⟩
  apply ((AddCircle.continuous_mk' (1:ℝ)).comp ((hf w).comp hr)).continuousAt.congr_of_eventuallyEq
  filter_upwards [Tiling.fixed w b x] with z hz
  rw [raw_phase,hz.1]
  rfl

/-- A phase agreeing at each stitch is constant on every zero-cost chain. -/
private theorem raw_phase_free (p : Marking) (f : Fin 4 → Glued p → ℝ)
    (hz : ∀ (i : Fin 6) (e b : Bool) (s : ℝ), s ∈ Icc 0 (width p i) →
      raw_phase p f (bank (terminal i e) b (width p i) s) = 0)
    {x y : Raw} {r : ℝ} (h : Chain (net p).leg x y r) (hr : r = 0) :
    raw_phase p f x = raw_phase p f y := by
  induction h with
  | stay => rfl
  | back _ ih => exact (ih hr).symm
  | join h k ih ik =>
    have a := (net p).bounded _ _ h
    have b := (net p).bounded _ _ k
    exact (ih (by linarith only [a,b,hr])).trans (ik (by linarith only [a,b,hr]))
  | @one x y r l =>
    have he : (net p).point x = (net p).point y :=
      free_eq (by rw [Free,← hr]; exact .one l)
    change Leg (width p) (shift p) _ _ _ at l
    cases l with
    | inside => unfold raw_phase; rw [he]
    | seam => unfold raw_phase; rw [he]
    | stitch i b c s t ht =>
      exact (hz i true b s ht.1).trans (hz i false c t ht.2.1).symm

/-- A map to the unit circle with an explicit lift on each pair of pants.
Only the designated bank has real boundary value one. All the other banks
have real boundary value zero, so the circle values match at every stitch. -/
theorem phase_test (p : Marking) (v : Fin 4) (j : Fin 3) :
    ∃ (F : Glued p → Phase) (f : Fin 4 → Glued p → ℝ),
      Continuous F ∧ (∀ w, Continuous (f w)) ∧
      (∀ w b x, F (place p w b x) = (f w (place p w b x) : Phase)) ∧
      ∀ (w : Fin 4) (k : Fin 3) (b : Bool) (s : ℝ), s ∈ Set.Icc 0 (width p (edgeAt w k)) →
        f w (place p w b (rim k (width p (edgeAt w k)) s)) =
          if w = v ∧ k = j then 1 else 0 := by
  obtain ⟨g,hg,he⟩ := cuff_separator p v j
  let f : Fin 4 → Glued p → ℝ := fun w => if w = v then g else 0
  have hf (w) : Continuous (f w) := by
    unfold f
    split
    · exact hg
    · exact continuous_const
  have hw (w : Fin 4) (k : Fin 3) (b : Bool) (s : ℝ) (hs : s ∈ Icc 0 (width p (edgeAt w k))) :
      f w (place p w b (rim k (width p (edgeAt w k)) s)) =
        if w = v ∧ k = j then 1 else 0 := by
    by_cases h : w = v
    · subst w
      simpa [f] using he k b s hs
    · simp [f,h]
  have hz (i : Fin 6) (e b : Bool) (s : ℝ) (hs : s ∈ Icc 0 (width p i)) :
      raw_phase p f (bank (terminal i e) b (width p i) s) = 0 := by
    have k := hw (terminal i e).1 (terminal i e).2 b s
    rw [terminal_edge] at k
    change (f (terminal i e).1
      (place p (terminal i e).1 b (rim (terminal i e).2 (width p i) s)) : Phase) = 0
    rw [k hs]
    split
    · exact AddCircle.coe_period (1:ℝ)
    · exact AddCircle.coe_zero (1:ℝ)
  let q : C(Raw, Glued p) := ⟨(net p).point,(actualTiling p).raw_cont⟩
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous (actualTiling p).onto
  let u : C(Raw, Phase) := ⟨raw_phase p f,raw_phase_cont p f hf⟩
  have hu : Function.FactorsThrough u q := by
    intro x y hxy
    exact raw_phase_free p f hz (point_iff_free.mp hxy) rfl
  refine ⟨hq.lift u hu,f,(hq.lift u hu).continuous,hf,?_,hw⟩
  intro w b x
  exact DFunLike.congr_fun (hq.lift_comp u hu) (w,b,x)

#print axioms phase_test
end
end Klein.Hexagonal.KleinMap
