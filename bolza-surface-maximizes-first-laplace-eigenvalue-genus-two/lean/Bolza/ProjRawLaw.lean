import ProjOpen
import ProjLawJet

/-! # Transport of the polynomial derivatives

Unlike the smooth projected functions, the scalar polynomial pieces
need only have regular germs almost everywhere. The local area theorem
identifies their germs under each generator. We use the same real
matrix rows on both the scalar and complex components.
-/
namespace Bolza.Quasi.Surface.MirrorGerm
open MeasureTheory Mirrors Lens Moment Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

abbrev Rows {d : ℕ} (M : Mat d) (C : Fin 3 → (Fin d → ℂ) → Fin d → ℂ) :=
  ∀ (i : Fin 3) (j : Fin d), ∃ (k l : Fin d) (u v : ℝ),
    (∀ w, M i w j = u*w k + v*w l) ∧ (∀ w, C i w j = u • w k + v • w l)

theorem t_rows : Rows T State.vect := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0,0,1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨1,0,-1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨2,0,1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨1,0,1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨0,0,-1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨2,0,1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨2,0,-1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨1,0,1,0,by simp [T],by simp [State.vect]⟩
  · exact ⟨0,0,-1,0,by simp [T],by simp [State.vect]⟩

theorem e_rows : Rows E State.extra := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0,1,1,0,by simp [E],by simp [State.extra]⟩
  · exact ⟨0,1,0,1,by simp [E],by simp [State.extra]⟩
  · exact ⟨0,1,1,0,by simp [E],by simp [State.extra]⟩
  · exact ⟨0,1,0,-1,by simp [E],by simp [State.extra]⟩
  · exact ⟨0,1,-(1/2),e,fun _ => rfl,by simp [State.extra,neg_div]⟩
  · exact ⟨0,1,e,1/2,fun _ => rfl,fun _ => rfl⟩


private theorem local_dir {F : ℂ → ℝ} (h : ContDiffAt ℝ 2 F 0) :
    HasFDerivAt F (innerSL ℝ (chartJet F).g) 0 := by
  have t := (h.differentiableAt (by norm_num)).hasFDerivAt
  rw [coord (fderiv ℝ F 0)] at t
  exact t

private theorem local_scale {F : ℂ → ℝ} (h : ContDiffAt ℝ 2 F 0) (r : ℝ) :
    (chartJet (fun z => r * F z)).g = r • (chartJet F).g := by
  rw [chartJet_mul contDiffAt_const h,(AtJet.constant r).2]
  simp only [Jet.mul,smul_zero,add_zero]

private theorem local_sum {F G : ℂ → ℝ} (h : ContDiffAt ℝ 2 F 0)
    (k : ContDiffAt ℝ 2 G 0) (u v : ℝ) :
    (chartJet (fun z => u * F z + v * G z)).g =
      u • (chartJet F).g + v • (chartJet G).g := by
  rw [← local_scale h u,← local_scale k v]
  exact congrArg Jet.g (chartJet_add (contDiffAt_const.mul h) (contDiffAt_const.mul k))

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {p : X → ℂ → X}
    {a : Frame (ENNReal.ofReal (4*Real.pi) • ν)} (b : MirrorGerm p a)

private theorem local_pull (i : Fin 3) (x : X) (f : X → ℝ)
    (h : ContDiffAt ℝ 2 (chart p f (a.g i x)) 0) :
    ContDiffAt ℝ 2 (chart p (f ∘ a.g i) x) 0 ∧
    grad p f (a.g i x) = b.A i x (grad p (f ∘ a.g i) x) := by
  let L := (b.A i x).toContinuousLinearEquiv.toContinuousLinearMap
  have e : chart p (f ∘ a.g i) x =ᶠ[𝓝 0] (chart p f (a.g i x) ∘ L) := by
    filter_upwards [b.germ i x] with z hz
    exact congrArg f hz
  have sm : ContDiffAt ℝ 2 (chart p f (a.g i x)) (L 0) := by rw [map_zero]; exact h
  have reg := (sm.comp (0:ℂ) L.contDiff.contDiffAt).congr_of_eventuallyEq e
  refine ⟨reg,?_⟩
  have t : HasFDerivAt (chart p f (a.g i x)) (innerSL ℝ (grad p f (a.g i x))) (L 0) := by
    rw [map_zero]
    exact local_dir h
  have w := ((t.comp 0 L.hasFDerivAt).congr_of_eventuallyEq e).unique (local_dir reg)
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z,rfl⟩ := (b.A i x).surjective y
  rw [(b.A i x).inner_map_map]
  exact congrArg (fun M : ℂ →L[ℝ] ℝ => M z) w

variable [TopologicalSpace X] {d : ℕ}

theorem raw_law (sys : PeriodDisk.BolzaSystole p) (charts : ∀ x, Disk.Chart ν (p x))
    {M : Mat d} {C : Fin 3 → (Fin d → ℂ) → Fin d → ℂ} (rows : Rows M C)
    (F : Fin d → Lp ℝ 2 (ENNReal.ofReal (4*Real.pi) • ν)) (law : Law a F M)
    (φ : Fin d → X → ℝ) (rep : ∀ j, (F j : X → ℝ) =ᵐ[ENNReal.ofReal (4*Real.pi) • ν] φ j)
    (sm : ∀ j, ∀ᵐ x ∂ENNReal.ofReal (4*Real.pi) • ν, ContDiffAt ℝ 2 (chart p (φ j) x) 0)
    (g : Fin d → Lp ℂ 2 (ENNReal.ofReal (4*Real.pi) • ν)) (r : ℝ)
    (dg : ∀ j, (g j : X → ℂ) =ᵐ[ENNReal.ofReal (4*Real.pi) • ν]
      fun x => r • star (grad p (φ j) x)) :
    ∀ i, ∀ᵐ x ∂ENNReal.ofReal (4*Real.pi) • ν, ∀ j, g j (a.g i x) = b.phase i x *
      (if i = 1 then C i (fun k => g k x) j else star (C i (fun k => g k x) j)) := by
  intro i
  have h := (ae_all_iff.mpr sm).and (ae_all_iff.mpr dg)
  filter_upwards [h,(a.mp i).quasiMeasurePreserving.ae h] with x hx hy
  intro j
  obtain ⟨k,l,u,v,w,W⟩ := rows i j
  obtain ⟨smooth,chain⟩ := b.local_pull i x (φ j) (hy.1 j)
  have eq : φ j ∘ a.g i =ᵐ[ENNReal.ofReal (4*Real.pi) • ν]
      fun z => u * φ k z + v * φ l z := by
    filter_upwards [(a.mp i).quasiMeasurePreserving.ae (rep j),law i,rep k,rep l]
      with z e t s d'
    simp only [Function.comp_apply,← e,t j,w,s,d']
  have reg : ContDiffAt ℝ 2 (fun z => u * chart p (φ k) x z + v * chart p (φ l) x z) 0 :=
    (contDiffAt_const.mul (hx.1 k)).add (contDiffAt_const.mul (hx.1 l))
  have germ := (charts x).regular_chart_eq (sys.embedded x) eq smooth reg
  have mix : grad p (φ j ∘ a.g i) x = u • grad p (φ k) x + v • grad p (φ l) x :=
    (congrArg Jet.g (chartJet_congr germ)).trans (local_sum (hx.1 k) (hx.1 l) u v)
  rw [hy.2 j,chain,mix,b.orient,W,hx.2 k,hx.2 l]
  simp only [phase,star_mul',star_add,star_smul,star_trivial,smul_add,star_star]
  rw [smul_comm u r,smul_comm v r]
  split <;> simp [star_smul,smul_add] <;> ring

#print axioms raw_law
end
end Bolza.Quasi.Surface.MirrorGerm
