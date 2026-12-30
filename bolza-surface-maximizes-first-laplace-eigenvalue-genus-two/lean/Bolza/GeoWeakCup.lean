import PeriodHodgeDeformation
import GeoWeakLagrangian

/-! Recovering the real intersection form by polarization.

The data on the reference surface use real linear maps. Polarizing the
norm of the harmonic summand determines the real part of the wedge
pairing in the reference coordinates. That suffices for testing against
a complex plane. -/
namespace Bolza.PeriodHodge.Surface
noncomputable section
set_option maxHeartbeats 1500000
variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (d : Surface H U V W)

theorem cup_embed_re (x : U) (z : Pair) :
    (d.cup x (d.embed z)).re =
      (d.cup x (d.embed (Pi.single 0 1)) * z 0 +
       d.cup x (d.embed (Pi.single 1 1)) * z 1).re := by
  obtain ⟨w,u,hx⟩ := d.split (d.mirror x)
  obtain ⟨y,hy⟩ := d.mirror.surjective (d.embed z)
  have coord (i : Fin 2) : d.cup x (d.embed (Pi.single i 1)) = star (u i) := by
    rw [← d.basis i,d.hermitian,hx,map_add,d.hol,d.dual,zero_add]
  have e := d.metric (x+y)
  rw [map_add,map_add,LinearMap.add_apply,map_add,map_add,d.metric,d.metric,
    d.hermitian y x] at e
  have r := congrArg Complex.re e
  simp only [Complex.add_re,Complex.ofReal_re,Complex.star_def,Complex.conj_re] at r
  rw [← d.mirror.norm_map (x+y),← d.mirror.norm_map x,← d.mirror.norm_map y,
    map_add,hx,hy,add_assoc (d.bar w),← map_add,d.orth,d.orth,d.unitary,d.unitary,d.unitary] at r
  rw [coord,coord]
  simp only [Pi.add_apply,Complex.sq_norm,Complex.normSq_apply,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.add_re,Complex.add_im] at r ⊢
  linarith only [r]

theorem cohom_snd_split (a : U × V) (w : W) (z : Pair)
    (e : a.2 = d.bar w + d.embed z) : (d.cohom a).2 = z := by
  funext i
  change d.cup (d.eta i) a.2 = z i
  rw [e,map_add,d.hol,d.dual,zero_add]

/-- Exact terms cancel by testing weak closedness against the two
potentials appearing in the reference Hodge decompositions. -/
theorem cohom_cup_re (a b : U × V) (ha : d.WeakClosed a) (hb : d.WeakClosed b) :
    (omega (d.cohom a) (d.cohom b)).re = (d.cup a.1 b.2 - d.cup b.1 a.2).re := by
  obtain ⟨u,p,hu⟩ := d.split a.2
  obtain ⟨v,q,hv⟩ := d.split b.2
  have e : d.cup a.1 (d.bar v) = d.cup b.1 (d.bar u) := by
    rw [ha v,hb u,hu,hv,map_add,map_add,d.closed,d.closed,d.stokes]
  change ((d.cohom a).1 0 * (d.cohom b).2 0 + (d.cohom a).1 1 * (d.cohom b).2 1 -
    ((d.cohom b).1 0 * (d.cohom a).2 0 + (d.cohom b).1 1 * (d.cohom a).2 1)).re = _
  rw [d.cohom_snd_split a u p hu,d.cohom_snd_split b v q hv,hu,hv,map_add,map_add,
    e,add_sub_add_left_eq_sub,Complex.sub_re,Complex.sub_re,d.cup_embed_re,d.cup_embed_re b.1]
  rfl

theorem beltrami_cup_re (h : H) (x y : U)
    (hx : d.WeakClosed (x,d.M h x)) (hy : d.WeakClosed (y,d.M h y)) :
    (omega (d.cohom (x,d.M h x)) (d.cohom (y,d.M h y))).re = 0 := by
  rw [d.cohom_cup_re _ _ hx hy]
  change (d.cup x (d.M h y) - d.cup y (d.M h x)).re = 0
  rw [d.commute h x y,sub_self,Complex.zero_re]

#print axioms cup_embed_re
#print axioms cohom_cup_re
#print axioms beltrami_cup_re
end
end Bolza.PeriodHodge.Surface
