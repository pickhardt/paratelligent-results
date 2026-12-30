import GeoFibration

/-! Independence of the product trivialization.

Compare two products first on the reference fiber. On every other
fiber the two comparisons are homotopic, by moving the base point
along the parameter segment. Therefore a comparison of periods in
one product gives the same homology readings in every product. -/
namespace Bolza.Geo.FiberComparison
open PC PeriodHodge PC.MarkedCycles Set
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {S X : Type} {atlas : Atlas S X} {s : S} {a : Parameters} {r : Reference}
    {d : SurfaceFamily a} {t : DiskProduct d.cover.π}
    (c : FiberComparison atlas s a r d t) (t' : DiskProduct d.cover.π)

/-- Change of the model fiber, evaluated over the chosen parameter. -/
def transfer (t t' : DiskProduct d.cover.π) (u : unitInterval) (x : t'.F) : t.F :=
  (t.trivialize (t'.trivialize.symm (segment u,x))).2

theorem transfer_cont (t t' : DiskProduct d.cover.π) :
    Continuous (Function.uncurry (transfer t t')) :=
  continuous_snd.comp (t.trivialize.continuous.comp (t'.trivialize.symm.continuous.comp
    ((segment_continuous.comp continuous_fst).prodMk continuous_snd)))

theorem transfer_same (t t' : DiskProduct d.cover.π) (u : unitInterval)
    (q : ℂ × ℂ) (h : a.affineFiber u q) :
    transfer t t' u (t'.trivialize (d.cover.affine (segment u,q))).2 =
      (t.trivialize (d.cover.affine (segment u,q))).2 := by
  have e : (t'.trivialize (d.cover.affine (segment u,q))).1 = segment u :=
    (t'.over _).trans (d.cover.affine_proj _ h)
  unfold transfer
  have p : (segment u,(t'.trivialize (d.cover.affine (segment u,q))).2) =
      t'.trivialize (d.cover.affine (segment u,q)) := Prod.ext e.symm rfl
  rw [p, Homeomorph.symm_apply_apply]

def readVia (γ : unitInterval → t'.F) : Lattice :=
  c.read fun v => transfer t t' 0 (γ v)

theorem readVia_free (H : unitInterval → unitInterval → t'.F)
    (hc : Continuous (Function.uncurry H)) (he : ∀ u, H u 1 = H u 0) :
    c.readVia t' (H 0) = c.readVia t' (H 1) :=
  c.free (fun u v => transfer t t' 0 (H u v))
    ((transfer_cont t t').comp (continuous_const.prodMk hc))
    (fun u => congrArg (transfer t t' 0) (he u))

theorem readVia_start (γ : Cycle) :
    d.coords t' (c.readVia t') 0 (param γ.x γ.y) = d.coords t c.read 0 (param γ.x γ.y) := by
  unfold SurfaceFamily.coords readVia
  apply congrArg c.read
  funext v
  apply transfer_same
  change γ.y v ^ 2 = a.poly ((0:ℝ):ℂ) (γ.x v)
  simpa [Parameters.poly] using γ.equation v v.property

theorem readVia_end (x y : ℝ → ℂ) (h : RegularLoop (a.poly 1) x y) :
    d.coords t' (c.readVia t') 1 (param x y) = d.coords t c.read 1 (param x y) := by
  let γ (v : unitInterval) := (t'.trivialize (d.cover.affine (segment 1,param x y v))).2
  have hx : ContinuousOn x (Icc (0:ℝ) 1) := fun v hv =>
    (h.diff v hv).continuousAt.continuousWithinAt
  have hp : Continuous (param x y) := hx.restrict.prodMk h.lift.restrict
  have hf (v : unitInterval) : a.affineFiber 1 (param x y v) := by
    change y v ^ 2 = a.poly ((1:ℝ):ℂ) (x v)
    rw [Complex.ofReal_one]
    exact h.onCurve v v.property
  have hc : Continuous γ := continuous_snd.comp (t'.trivialize.continuous.comp
    (d.cover.affine_cont.comp_continuous (continuous_const.prodMk hp) hf))
  have he : γ 1 = γ 0 := by
    have hp' : param x y 1 = param x y 0 := Prod.ext h.closedX h.closedY
    unfold γ
    rw [hp']
  have move := c.free (fun u v => transfer t t' u (γ v)) ((transfer_cont t t').comp
    (continuous_fst.prodMk (hc.comp continuous_snd))) (fun u => congrArg (transfer t t' u) he)
  refine move.trans ?_
  apply congrArg c.read
  funext v
  exact transfer_same t t' 1 _ (hf v)

def via : FiberComparison atlas s a r d t' where
  read := c.readVia t'
  free := c.readVia_free t'
  start γ j := by rw [c.readVia_start]; exact c.start γ j
  form := c.form
  hodge := c.hodge
  integrate f hf x y h := by rw [c.readVia_end _ _ _ h]; exact c.integrate f hf x y h

def fibration : Fibration atlas s a r where
  family := d
  comparison := c.via

#print axioms readVia_start
#print axioms readVia_end
#print axioms fibration
end
end Bolza.Geo.FiberComparison
