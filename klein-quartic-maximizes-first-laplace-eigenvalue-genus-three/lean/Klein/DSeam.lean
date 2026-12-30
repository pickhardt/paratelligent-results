import DGate
import DSide
import DSector
import DGeodesic

/-! # Isometric balls along the open seams

Reflect the second copy of a tile across its common seam with the first.
All other sides are strictly separated from the center. The hyperbolic
segment joining opposite copies admits an exact subdivision at the seam,
so its two pieces realize the distance in the chain quotient. -/
namespace Klein.Hexagonal
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

theorem seam_chart (p : Marking) (v : Fin 4) (b : Bool) (x : Hull) (j : Fin 3)
    (hx : LiesOn (2*(j.val : Fin 6)+1) x)
    (off : ∀ k, k ≠ (2*(j.val : Fin 6)+1) → ¬ LiesOn k x) :
    HyperbolicAt (place p v b x) := by
  let i := 2*(j.val : Fin 6)+1
  let a := width p (edgeAt v 0)
  let d := width p (edgeAt v 1)
  let c := width p (edgeAt v 2)
  have ha : 0 < a := width_pos p _
  have hd : 0 < d := width_pos p _
  have hc : 0 < c := width_pos p _
  let f := develop (tile a d c)
  let o := f x
  let m := reflection a d c i
  let S := support a d c i
  have fix (q : UnitVector) (h : S q = 0) : m q = q := reflection_fix a d c i q h
  have fixo : m o = o := fix o ((support_develop_zero ha hd hc i x).mpr hx)
  have radius (q : UnitVector) : dist (m q) o = dist q o := by
    exact (congrArg (dist (m q)) fixo.symm).trans (m.dist_eq q o)
  let g (t : Bool) (y : Hull) := if t then f y else m (f y)
  let dev (y : Raw) := g y.2.1 y.2.2
  have center : dev (v,b,x) = o := by
    cases b
    · exact fixo
    · rfl
  have gd (t : Bool) (y z : Hull) : dist (g t y) (g t z) =
      chordCost (corners (width p) v) y z := by
    rw [chord_dist]
    cases t
    · exact m.dist_eq _ _
    · rfl
  have gr (t : Bool) (y : Hull) : dist (g t y) o = dist (f y) o := by
    cases t
    · exact radius _
    · rfl
  obtain ⟨R,hR,k⟩ := local_supports ha hd hc x
  let r := R / 3
  have hr : 0 < r := by unfold r; positivity
  have hrR : 3*r = R := by unfold r; ring
  have inside (q : UnitVector) (h : dist q o < r) (u : 0 ≤ S q) :
      ∃ y, f y = q := by
    apply (tile_halfplanes ha hd hc q).mpr
    intro l
    by_cases e : l = i
    · exact e.symm ▸ u
    exact (k q (lt_of_lt_of_le h (by linarith only [hr,hrR])) l (off l e)).le
  have nearSide {t : Bool} {y : Hull} {l : Fin 6}
      (h : dist (g t y) o < 3*r) (hy : LiesOn l y) : l = i := by
    by_contra ne
    rw [gr,hrR] at h
    exact (k (f y) h l (off l ne)).ne' ((support_develop_zero ha hd hc l y).mpr hy)
  have jump (y z : Raw) (s : y.1 = v)
      (h : dist (dev y) (dev (v,b,x)) < 3*r)
      (l : (net p).leg y z 0 ∨ (net p).leg z y 0) : z.1 = v ∧ dev y = dev z := by
    rw [center] at h
    rcases cross_of_leg l with ⟨e,t⟩|⟨u,w,su,sz,sy⟩|⟨u,e,b',c',s',t',_,eq,_⟩
    · obtain ⟨w,yb,t₁⟩ := y
      obtain ⟨w',zb,t₂⟩ := z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      change w = v at s
      subst w
      have ft : f t₁ = f t₂ := t
      exact ⟨rfl,by simp only [dev,g,ft]⟩
    · have on : LiesOn (2 * (u.val : Fin 6) + 1) y.2.2 := su.symm ▸ seamPoint_liesOn u w
      have side : LiesOn i y.2.2 := nearSide h on ▸ on
      have e : m (f y.2.2) = f y.2.2 :=
        fix _ ((support_develop_zero ha hd hc i _).mpr side)
      refine ⟨sz.symm.trans s,?_⟩
      simp only [dev,g,←sy,e,ite_self]
    · rw [eq] at h
      have e := nearSide h (rim_liesOn (terminal u e).2 (width p u) s')
      have ne : ∀ k l : Fin 3, 2 * (k.val : Fin 6) ≠ 2 * (l.val : Fin 6) + 1 := by decide
      exact (ne _ j e).elim
  let P : Patch p := ⟨fun s => s.1 = v,dev,(v,b,x),rfl,r,hr,by
    intro w t y z e
    change w = v at e
    subst w
    exact (gd t y z).le,jump⟩
  have mixed (y z : Hull) (hy : dist (f y) o < r) (hz : dist (m (f z)) o < r) :
      (net p).gap (v,true,y) (v,false,z) ≤ dist (f y) (m (f z)) := by
    have h₁ : 0 ≤ S (f y) := support_develop_nonneg ha hd hc i _
    have h₂ : S (m (f z)) ≤ 0 :=
      (reflection_support a d c i _).le.trans
        (neg_nonpos.mpr (support_develop_nonneg ha hd hc i _))
    obtain ⟨q,hq,between⟩ := split_mix (f y) (m (f z)) S (linear_support a d c i) h₁ h₂
    obtain ⟨w,hw⟩ := inside q (between.ball o hy hz) hq.ge
    have side : LiesOn i w := (support_develop_zero ha hd hc i _).mp
      ((congrArg S hw).trans hq)
    obtain ⟨s,_,es⟩ := side.seam (j:=j)
    have eq : place p v true w = place p v false w := by rw [←es]; exact seams p v true j s
    have fw : m (f w) = q := by rw [hw]; exact fix q hq
    have a₁ : dist (place p v true y) (place p v true w) ≤ dist (f y) q := by
      rw [←hw]
      exact (net p).realized (direct p (x:=(v,true,y)) (y:=(v,true,w)) rfl)
    have a₂ : dist (place p v false w) (place p v false z) ≤ dist q (m (f z)) := by
      rw [←fw,m.dist_eq]
      exact (net p).realized (direct p (x:=(v,false,w)) (y:=(v,false,z)) rfl)
    rw [eq] at a₁
    rw [←between.split]
    exact (dist_triangle _ _ _).trans (add_le_add a₁ a₂)
  apply P.chart
  · intro q hq
    change dist q (dev (v,b,x)) < r at hq
    rw [center] at hq
    rcases le_total 0 (S q) with h|h
    · obtain ⟨y,hy⟩ := inside q hq h
      exact ⟨(v,true,y),rfl,hy⟩
    · have h' : 0 ≤ S (m q) :=
        (neg_nonneg.mpr h).trans (reflection_support a d c i q).ge
      obtain ⟨y,hy⟩ := inside (m q) ((radius q).trans_lt hq) h'
      exact ⟨(v,false,y),rfl,(congrArg m hy).trans (reflection_twice _ _ _ _ _)⟩
  · rintro ⟨w,t,y⟩ ⟨u,s,z⟩ ⟨hw,hy⟩ ⟨hu,hz⟩
    change w = v at hw
    change u = v at hu
    subst w u
    change dist (g t y) (dev (v,b,x)) < r at hy
    change dist (g s z) (dev (v,b,x)) < r at hz
    rw [center] at hy hz
    change _ ≤ dist (g t y) (g s z)
    by_cases eq : t = s
    · subst s
      rw [gd]
      exact (net p).le (.one (.inside ..))
    cases t <;> cases s
    · exact (eq rfl).elim
    · rw [Net.comm,dist_comm]
      exact mixed z y hz hy
    · exact mixed y z hy hz
    · exact (eq rfl).elim

#print axioms seam_chart
end
end Klein.Hexagonal
