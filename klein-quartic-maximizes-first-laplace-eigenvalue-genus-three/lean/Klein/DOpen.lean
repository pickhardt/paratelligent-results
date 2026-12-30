import DHull
import DPlane

/-! # Local inversion of the hexagon parametrization

Perturb three independent corner weights to realize a prescribed
displacement in the ambient vector space. The resulting weights need
only be positive. A common rescaling has no effect on their image.
-/

namespace Klein.Hexagonal
open Real Finset UnitVector Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000

/-- A point of the upper sheet lies in the hull as soon as a positive
multiple of it has a nonzero vector of nonnegative weights. -/
theorem realize_moments (v : Corners) (w : Fin 6 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (p : UnitVector) (l : ℝ) (hl : 0 < l)
    (ht : moment v w time = l * p.time)
    (hx : moment v w UnitVector.x = l * p.x)
    (hy : moment v w UnitVector.y = l * p.y) :
    ∃ u : Hull, (∀ i, u.val i = w i / ∑ j, w j) ∧ develop v u = p := by
  let s := ∑ i, w i
  let u : Hull := ⟨fun i => w i / s, fun i => div_nonneg (hw i) hs.le, by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hs.ne'⟩
  have coord (f : UnitVector → ℝ) : moment v u.val f = moment v w f / s := by
    simp only [moment,u,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, sum_mul]
  have norm : gram v u u = (l / s)^2 := by
    rw [gram_moments,coord,coord,coord,ht,hx,hy]
    calc
      _ = (l / s)^2 * (p.time^2 - p.x^2 - p.y^2) := by ring
      _ = _ := by rw [p.norm, mul_one]
  have hsq : √(gram v u u) = l / s := by rw [norm, sqrt_sq (div_pos hl hs).le]
  have sn : s ≠ 0 := hs.ne'
  refine ⟨u, fun _ => rfl, vector_ext ?_ ?_ ?_⟩
  · simp only [develop,hsq,coord,ht]
    field_simp
  · simp only [develop,hsq,coord,hx]
    field_simp
  · simp only [develop,hsq,coord,hy]
    field_simp

private def adjust (u : Hull) (A B C : ℝ) : Fin 6 → ℝ :=
  fun i => u.val i + (if i = 0 then A else 0) +
    (if i = 1 then B else 0) + (if i = 2 then C else 0)

private theorem adjust_moment (v : Corners) (u : Hull) (A B C : ℝ)
    (f : UnitVector → ℝ) :
    moment v (adjust u A B C) f =
      moment v u.val f + A * f (v 0) + B * f (v 1) + C * f (v 2) := by
  simp [moment, adjust, add_mul, sum_add_distrib, ite_mul]

theorem tile_open_positive {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : Hull) (hu : ∀ i, 0 < u.val i) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.ball (develop (tile a b c) u) r,
      ∃ z : Hull, (∀ i, 0 < z.val i) ∧ develop (tile a b c) z = p := by
  let d := crossing a b c
  let v := tile a b c
  let L := √(gram v u u)
  have hL : 0 < L := gram_root_pos v u
  let o := develop v u
  let A := fun p : UnitVector => (L * p.y - moment v u.val UnitVector.y) / sinh a
  let C := fun p : UnitVector => (L * p.x - moment v u.val UnitVector.x) / sinh d
  let B := fun p : UnitVector =>
    L * p.time - moment v u.val time - A p * cosh a - C p * cosh d
  let W := fun (p : UnitVector) => adjust u (A p) (B p) (C p)
  have ca : Continuous A :=
    ((continuous_const.mul continuous_y).sub continuous_const).div_const _
  have cc : Continuous C :=
    ((continuous_const.mul continuous_x).sub continuous_const).div_const _
  have cb : Continuous B :=
    (((continuous_const.mul continuous_time).sub continuous_const).sub
      (ca.mul continuous_const)).sub (cc.mul continuous_const)
  have cw (i : Fin 6) : Continuous (fun p => W p i) := by
    unfold W adjust
    split_ifs <;> exact Continuous.add (Continuous.add (Continuous.add continuous_const
      (by first | exact ca | exact continuous_const)) (by first | exact cb | exact continuous_const))
      (by first | exact cc | exact continuous_const)
  have ha0 : A o = 0 := by
    change (L * (_ / L) - _) / _ = _
    rw [mul_div_cancel₀ _ hL.ne', sub_self, zero_div]
  have hc0 : C o = 0 := by
    change (L * (_ / L) - _) / _ = _
    rw [mul_div_cancel₀ _ hL.ne', sub_self, zero_div]
  have hb0 : B o = 0 := by
    change L * (_ / L) - _ - A o * _ - C o * _ = _
    rw [mul_div_cancel₀ _ hL.ne', sub_self, ha0, hc0]
    ring
  have hpos : ∀ᶠ p in 𝓝 o, ∀ i, 0 < W p i := by
    refine eventually_all.mpr fun i => (cw i).continuousAt.eventually
      (lt_mem_nhds ?_)
    simpa only [W,adjust,ha0,hb0,hc0,ite_self,add_zero] using hu i
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hpos
  refine ⟨r,hr,?_⟩
  intro p hp
  have wt : ∀ i, 0 < W p i := h hp
  have ws := sum_pos (fun i (_ : i ∈ univ) => wt i) univ_nonempty
  have v0 : v 0 = north a base := rfl
  have v1 : v 1 = base := rfl
  have v2 : v 2 = east d base := rfl
  have ht : moment v (W p) time = L * p.time := by
    unfold W
    rw [adjust_moment,v0,v1,v2]
    simp only [north,swap,east,base,mul_one,mul_zero,add_zero,B]
    ring
  have hx : moment v (W p) UnitVector.x = L * p.x := by
    unfold W
    rw [adjust_moment,v0,v1,v2]
    simp only [north,swap,east,base,mul_one,mul_zero,add_zero,C]
    rw [div_mul_cancel₀ _ (sinh_pos_iff.mpr (crossing_pos ha hb c)).ne']
    ring
  have hy : moment v (W p) UnitVector.y = L * p.y := by
    unfold W
    rw [adjust_moment,v0,v1,v2]
    simp only [north,swap,east,base,mul_one,mul_zero,add_zero,A]
    rw [div_mul_cancel₀ _ (sinh_pos_iff.mpr ha).ne']
    ring
  obtain ⟨z,hz,he⟩ := realize_moments v (W p) (fun i => (wt i).le) ws p L hL ht hx hy
  exact ⟨z, fun i => by rw [hz]; exact div_pos (wt i) ws, he⟩

theorem tile_open {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Hull)
    (hx : ∀ i, 0 < x.val i) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (develop (tile a b c) x) r ⊆
      Set.range (develop (tile a b c)) := by
  obtain ⟨r,hr,h⟩ := tile_open_positive (c:=c) ha hb x hx
  refine ⟨r,hr,fun p hp => ?_⟩
  obtain ⟨z,_,he⟩ := h p hp
  exact ⟨z,he⟩

#print axioms tile_open
end
end Klein.Hexagonal
