import TwentyNormal
import TwentyAxesSpin
import NineteenActionLp
import NineteenClamp

/-! # Equivariance of the six-disk partition of unity

The generator table acts both on surface points and on coefficient
vectors. Its stabilizer words use only conjugation and rotation, which
preserve every cutoff. Outside a disk the extended coordinate can be
arbitrary as long as its weight vanishes. We handle that case by
running the stabilizer backwards. -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 17000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- C is the base disk and κ gives the six inverse disk coordinates.
Only points with a nonzero cutoff require an inverse. -/
structure BlendAtlas (a : Frame μ) (C : ℂ → X) (κ : Fin 6 → X → ℂ) : Prop where
  rel : Relations (a.g 0) (a.g 1) (a.g 2)
  flip : ∀ z, ‖z‖ < 1 → a.g 0 (C z) = C (star z)
  rot : ∀ z, ‖z‖ < 1 → a.g 1 (C z) = C (spin z)
  recover : ∀ j z, ‖z‖^2 ≤ 0.23 → κ j (a.act (Flag.head j) (C z)) = z
  active : ∀ j x, capped (‖κ j x‖^2) ≠ 0 →
    ∃ z, ‖z‖^2 ≤ 0.23 ∧ a.act (Flag.head j) (C z) = x

namespace BlendAtlas
open Flag

private def change : Letter → ℂ → ℂ := fun i z => if i = 0 then star z else spin z

private theorem change_onto (i : Letter) : Function.Surjective (change i) := by
  intro z
  by_cases h : i = 0
  · exact ⟨star z, by simp only [change,if_pos h,star_star]⟩
  · refine ⟨spin (spin (spin (spin (spin (spin (spin z)))))),?_⟩
    rw [change,if_neg h,spin_four,spin_four,neg_neg]

private theorem turn_onto (w : Word) : Function.Surjective (run change w) := by
  induction w with
  | nil => exact fun z => ⟨z,rfl⟩
  | cons i w ih =>
    intro z
    obtain ⟨u,rfl⟩ := change_onto i z
    obtain ⟨v,rfl⟩ := ih u
    exact ⟨v,rfl⟩

private theorem turn_norm (w : Word) (z : ℂ) : ‖run change w z‖ = ‖z‖ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [run,change]
    split
    · rw [norm_star,ih]
    · rw [norm_spin,ih]

private theorem letters (i : Letter) (j : Fin 6) :
    ∀ b ∈ (move i j).2, b = 0 ∨ b = 1 := by
  fin_cases i <;> fin_cases j <;> decide

private def permute (i : Letter) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (fun j => (move i j).1) (Finite.injective_iff_bijective.mp (by
    have t : ∀ k : Fin 3, ∀ b c : Fin 6, (move k b).1 = (move k c).1 → b = c := by decide
    exact fun {b c} => t i b c))

private theorem move_run {Y : Type} (g : Letter → Y → Y) (B : ℂ → Y)
    (rel : Relations (g 0) (g 1) (g 2)) (flip : ∀ z, ‖z‖ < 1 → g 0 (B z) = B (star z))
    (rot : ∀ z, ‖z‖ < 1 → g 1 (B z) = B (spin z))
    (i : Letter) (j : Fin 6) (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    g i (run g (head j) (B z)) =
      run g (head (permute i j)) (B (run change (move i j).2 z)) := by
  have m (w : Word) (h : ∀ b ∈ w, b = 0 ∨ b = 1) :
      run g w (B z) = B (run change w z) := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      rw [run,run,ih (fun b e => h b (List.mem_cons_of_mem _ e))]
      have hn : ‖run change w z‖ < 1 := by rw [turn_norm]; nlinarith
      rcases h k (List.mem_cons_self) with rfl|rfl
      · exact flip _ hn
      · exact rot _ hn
  rw [head_step rel,m _ (letters i j)]
  rfl

private theorem point_run (a : Frame μ) (w : Word) (x : X) :
    a.act w x = run (fun k => a.g k) w x := by
  induction w <;> simp_all only [Frame.act,run]

private theorem mat_run {d : ℕ} (M : Mat d) (w : Word) (v : Fin d → ℝ) :
    transform M w v = run M w v := by
  induction w <;> simp_all only [transform,run]

variable {a : Frame μ} {C : ℂ → X} {κ : Fin 6 → X → ℂ} (b : BlendAtlas a C κ)

include b in
private theorem mapped (i : Letter) (j : Fin 6) (z : ℂ) (hz : ‖z‖^2 ≤ 0.23) :
    a.g i (a.act (head j) (C z)) =
      a.act (head (permute i j)) (C (run change (move i j).2 z)) := by
  rw [point_run,point_run]
  exact move_run (fun k => a.g k) C b.rel b.flip b.rot i j z hz

include b in
private theorem weight (i : Letter) (x : X) (j : Fin 6) :
    capped (‖κ (permute i j) (a.g i x)‖^2) = capped (‖κ j x‖^2) ∧
    (capped (‖κ j x‖^2) ≠ 0 → ‖κ j x‖^2 ≤ 0.23 ∧
      κ (permute i j) (a.g i x) = run change (move i j).2 (κ j x)) := by
  by_cases h : capped (‖κ j x‖^2) ≠ 0
  · obtain ⟨z,hz,rfl⟩ := b.active j x h
    rw [b.recover j z hz,b.mapped i j z hz,b.recover _ _ (by rwa [turn_norm]),turn_norm]
    exact ⟨rfl,fun _ => ⟨hz,rfl⟩⟩
  refine ⟨?_,fun e => (h e).elim⟩
  rw [not_not.mp h]
  by_contra k
  obtain ⟨u,hu,e⟩ := b.active (permute i j) (a.g i x) k
  obtain ⟨z,rfl⟩ := turn_onto (move i j).2 u
  have hz : ‖z‖^2 ≤ 0.23 := by rwa [turn_norm] at hu
  rw [← b.mapped i j z hz] at e
  have eq := (a.g i).injective e
  rw [← eq,b.mapped i j z hz,b.recover _ _ hu,turn_norm] at k
  apply h
  rwa [← eq,b.recover j z hz]

variable {d : ℕ} {M : Mat d} {t : Family} {e : Fin d → Fin 6 → Axes}

def average (κ : Fin 6 → X → ℂ) (t : Family) (e : Fin d → Fin 6 → Axes) (k : Fin d) (x : X) :=
  (∑ j, capped (‖κ j x‖^2) * (e k j).raw t (κ j x)) / ∑ j, capped (‖κ j x‖^2)

private def term (κ : Fin 6 → X → ℂ) (t : Family) (e : Fin d → Fin 6 → Axes)
    (x : X) (j : Fin 6) := capped (‖κ j x‖^2) • (fun k => (e k j).raw t (κ j x))

omit [MeasurableSpace X] in
private theorem avg_vec (x : X) :
    (fun k => average κ t e k x) =
      (∑ j, capped (‖κ j x‖^2))⁻¹ • ∑ j, term κ t e x j := by
  funext k
  rw [average,div_eq_inv_mul,Pi.smul_apply,Finset.sum_apply]
  rfl

include b in
theorem law (F : Fin d → Lp ℝ 2 μ)
    (hf : ∀ k, (F k : X → ℝ) =ᵐ[μ] average κ t e k)
    (lin : LinearAction M) (rel : Relations (M 0) (M 1) (M 2))
    (B : ℂ → Fin d → ℝ) (flip : ∀ z, B (star z) = M 0 (B z))
    (rot : ∀ z, B (spin z) = M 1 (B z))
    (axes : ∀ k j z, (e k j).raw t z = transform M (head j) (B z) k) :
    Law a F M := by
  intro i
  have all := ae_all_iff.mpr hf
  filter_upwards [all,(a.mp i).quasiMeasurePreserving.ae all] with x u v
  let L := wordLinear lin [i]
  have hL (y : Fin d → ℝ) : L y = M i y := rfl
  have mass : (∑ j, capped (‖κ j (a.g i x)‖^2)) = ∑ j, capped (‖κ j x‖^2) := by
    rw [← Equiv.sum_comp (permute i) (fun j => capped (‖κ j (a.g i x)‖^2))]
    exact Finset.sum_congr rfl (fun j _ => (b.weight i x j).1)
  have col : (∑ j, term κ t e (a.g i x) j) = L (∑ j, term κ t e x j) := by
    rw [← Equiv.sum_comp (permute i) (term κ t e (a.g i x)),map_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨w,h⟩ := b.weight i x j
    rw [term,term,w,map_smul]
    by_cases m : capped (‖κ j x‖^2) = 0
    · rw [m,zero_smul,zero_smul]
    obtain ⟨hz,r⟩ := h m
    rw [r,hL]
    simp only [axes,mat_run]
    exact congrArg (fun y : Fin d → ℝ => capped (‖κ j x‖^2) • y)
      (move_run M B rel (fun z _ => (flip z).symm) (fun z _ => (rot z).symm) i j _ hz).symm
  suffices eq : (fun k => F k (a.g i x)) = L (fun k => F k x) from congrFun eq
  rw [funext v,funext u,avg_vec,avg_vec,mass,col,map_smul]

include b in
theorem lawT (F : Fin 3 → Lp ℝ 2 μ)
    (f : ∀ k, (F k : X → ℝ) =ᵐ[μ] average κ .T axesT k) : Law a F T :=
  b.law F f linearT relT bareT bareT_star bareT_spin axesT_raw

include b in
theorem lawE (F : Fin 2 → Lp ℝ 2 μ)
    (f : ∀ k, (F k : X → ℝ) =ᵐ[μ] average κ .E axesE k) : Law a F E :=
  b.law F f linearE relE bareE bareE_star bareE_spin axesE_raw

include b in
theorem lawU (F : Fin 4 → Lp ℝ 2 μ)
    (f : ∀ k, (F k : X → ℝ) =ᵐ[μ] average κ .U axesU k) : Law a F U :=
  b.law F f linearU relU bareU bareU_star bareU_spin axesU_raw

#print axioms lawT
#print axioms lawE
#print axioms lawU
end BlendAtlas
end
end Bolza.Quasi.Mirrors
