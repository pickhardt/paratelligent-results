import RGlLift

/-! # Gluing local potentials on the open unit disk

Fix an endpoint x and consider all rays to endpoints y close to x. A
single finite subdivision works for the entire family. The transition
constant at the end of the last segment is therefore independent of y.
Uniqueness along a ray then identifies these endpoint germs with the
values of one function on the disk.
-/
namespace Bolza.Geo
open Filter Topology Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace DiskGlue
variable {F : ℂ → ℂ → ℂ} {x : ℂ}

theorem radial (hx : x ∈ ball (0:ℂ) 1) (r : unitInterval) : r.val • x ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) r.property.2) hx

private theorem patch (compat : ∀ p ∈ ball (0:ℂ) 1, ∀ᶠ q in 𝓝 p, Match F (F p) q)
    (hx : x ∈ ball (0:ℂ) 1) (r : unitInterval) :
    ∃ U : Set unitInterval, IsOpen U ∧ r ∈ U ∧
      ∀ᶠ y in 𝓝 x, ∀ t ∈ U, Match F (F (r.val • x)) (t.val • y) := by
  let m := fun p : unitInterval × ℂ => p.1.val • p.2
  have cont : Continuous m := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
  have nb := (cont.tendsto (r,x)).eventually (compat _ (radial hx r))
  obtain ⟨U,V,o,hr,ov,hx',sub⟩ := mem_nhds_prod_iff'.mp nb
  refine ⟨U,o,hr,?_⟩
  filter_upwards [ov.mem_nhds hx'] with y hy
  exact fun t ht => sub (show (t,y) ∈ U ×ˢ V from ⟨ht,hy⟩)

theorem finish (compat : ∀ p ∈ ball (0:ℂ) 1, ∀ᶠ q in 𝓝 p, Match F (F p) q)
    (hx : x ∈ ball (0:ℂ) 1) : Good F x 1 := by
  choose U o mem patchU using patch compat hx
  obtain ⟨t,h₀,mono,⟨N,hN⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc (a:=0) (b:=1) zero_le_one o
      (fun r _ => Set.mem_iUnion.mpr ⟨r,mem r⟩)
  have good (n : ℕ) : Good F x (t n).val := by
    induction n with
    | zero => rw [h₀]; exact start F x
    | succ n ih =>
      obtain ⟨r,hr⟩ := sub n
      have st : (t n).val ≤ (t (n+1)).val := mono (Nat.le_succ n)
      apply ih.extend (E:=F (r.val • x)) (t n).property.1 st
      filter_upwards [patchU r] with y hy
      intro u hu
      let v : unitInterval := ⟨u,le_trans (t n).property.1 hu.1,
        le_trans hu.2 (t (n+1)).property.2⟩
      exact hy v (hr (show v ∈ Icc (t n) (t (n+1)) from ⟨hu.1,hu.2⟩))
  simpa only [hN N le_rfl] using good N

open Classical in
def endpoint (F : ℂ → ℂ → ℂ) (y : ℂ) :=
  if h : ∃ f : ℝ → ℂ, Lift F y 1 f then h.choose 1 else (0:ℂ)

theorem Lift.endpoint_eq {y : ℂ} {f : ℝ → ℂ} (h : Lift F y 1 f) : endpoint F y = f 1 := by
  let e := show ∃ g : ℝ → ℂ, Lift F y 1 g from ⟨f,h⟩
  rw [endpoint,dif_pos e]
  exact Lift.unique e.choose_spec h

end DiskGlue
open DiskGlue

theorem disk_glue (F : ℂ → ℂ → ℂ) (compat : ∀ x ∈ Metric.ball (0:ℂ) 1,
    ∀ᶠ y in 𝓝 x, ∃ a : ℂ, ∀ᶠ z in 𝓝 y, F x z = F y z + a) :
    ∃ G : ℂ → ℂ, ∀ x ∈ Metric.ball (0:ℂ) 1, ∃ a : ℂ, ∀ᶠ z in 𝓝 x, G z = F x z + a := by
  refine ⟨endpoint F,?_⟩
  intro x hx
  obtain ⟨a,ha⟩ := finish (F:=F) compat hx
  refine ⟨a,?_⟩
  filter_upwards [ha] with z hz
  obtain ⟨f,hf,e⟩ := hz
  rw [hf.endpoint_eq]
  simpa only [one_smul] using e

#print axioms disk_glue
end
end Bolza.Geo
