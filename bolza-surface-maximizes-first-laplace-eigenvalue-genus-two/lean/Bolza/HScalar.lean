import HScalarConstruct
import ProjCoordinates

/-! # The scalar patches of the constructed realization

The raw field and the numerator of the corrected field must use the
same central polynomial on a neighborhood. An almost-everywhere value
identity alone would not suffice for this step. We use the interior
representative, then fit the adjacent terms in this same coordinate. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
open Mirrors.Flag
variable {d : ℕ} {t : Family} {e : Fin d → Fin 6 → Axes}
    {M : Mat d} {code : ℝ → ℝ → Fin d → ℝ} {v : ℂ → Fin d → ℝ}

theorem register_base (M : Mat d) (eq : Registers code v)
    {z : Triangle.Plane} (hz : z ∈ interior Triangle.T)
    (hi : q.grid.chart 0 z ∈ @interior X _ (q.grid.tile 0)) (i : Fin d) :
    (fun w => q.newField (chartValue M code i) (p q.center w)) =ᶠ[𝓝 (Triangle.cpx z)]
      fun w => v w i := by
  filter_upwards [q.newField_base (chartValue M code i) hz hi] with w hw
  obtain ⟨u,hu,rfl,h⟩ := hw
  obtain ⟨b,c⟩ := Triangle.chart_unparam hu
  rw [h,chartValue,eq _ c,b,Flag.word_zero]
  rfl

theorem register_interior (eq : Registers code v)
    (axes : ∀ i k z, (e i (split k).1).raw t (diskSpin (split k).2 z) =
      transform M (word k) (v z) i)
    (i : Fin d) (k : Fin 96) {x : X} (hx : x ∈ @interior X _ (q.grid.tile k)) :
    q.newField (chartValue M code i) x = (e i (split k).1).raw t (q.point (split k).1 x) := by
  letI : TopologicalSpace (q.res.model (area_volume ν)).X := inferInstanceAs (TopologicalSpace X)
  have onTile : x ∈ q.grid.chart k '' Triangle.T :=
    (tile_image q.res q.lengths q.orbit charts k).symm.subset (interior_subset hx)
  obtain ⟨z,hz,rfl⟩ := onTile
  obtain ⟨b,c⟩ := Triangle.chart_unparam hz
  have bound : ‖primary k z‖^2 ≤ 0.41 := by linarith only [primary_bound k hz]
  rw [q.newField_on _ k hz hx,chartValue,eq _ c,b,q.grid_disk k hz,point,
    Window.recover _ (q.disk_inj _) bound,primary,axes]

theorem scalar_germs (eq : Registers code v)
    (axes : ∀ i k z, (e i (split k).1).raw t (diskSpin (split k).2 z) =
      transform M (word k) (v z) i)
    (h : q.Reflections t e) (i : Fin d) :
    ∀ᵐ y ∂area ν, ∃ l : Pieces t,
      (chart p (q.newField (chartValue M code i)) y =ᶠ[𝓝 0] l.P) ∧
      (chart p (q.blend t (e i)) y =ᶠ[𝓝 0] fun w => l.num w / l.den w) := by
  apply q.transfer
  intro k
  filter_upwards [full_triangle,q.tile_interior k,q.clean k,h i k] with z hz hi c a
  let y := q.grid.chart k z
  let b := (split k).1
  let l := leftSlot k
  let r := rightSlot k
  obtain ⟨Z,⟨D⟩,pr⟩ := q.principal k hz
  let P := fun w => (e i b).raw t (Z w)
  have raw : chart p (q.newField (chartValue M code i)) y =ᶠ[𝓝 0] P := by
    have s : ContinuousAt (fun w : ℂ => w / 2) 0 := by fun_prop
    have sc : ContinuousAt (Tube.scaled p y) 0 :=
      ((charts y).cont.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))).comp s
    have at0 : Tube.scaled p y 0 ∈ @interior X _ (q.grid.tile k) := by
      rw [Tube.scaled,zero_div,centered.center]
      exact hi
    have inside : ∀ᶠ w in 𝓝 (0:ℂ), Tube.scaled p y w ∈ @interior X _ (q.grid.tile k) :=
      sc (isOpen_interior.mem_nhds at0)
    filter_upwards [inside,pr] with w hw hp
    exact (q.register_interior eq axes i k hw).trans (congrArg ((e i b).raw t) hp.1)
  have sideH := a hz c Z ⟨D⟩ (pr.mono (fun _ g => g.1))
  obtain ⟨el,ol,U,A,ul,hl⟩ := q.fit transition_diff c (sideH l (Or.inl rfl))
  obtain ⟨er,orr,V,B,vr,hr⟩ := q.fit transition_diff c (sideH r (Or.inr rfl))
  let L : Lens.Local := ⟨primary k z,primary_bound k hz,ol,orr,e i b,el,er⟩
  obtain ⟨sm,j⟩ := D.raw (e i b) t
  obtain ⟨u,ha,va,ga,ra⟩ := ul.jets sm
  obtain ⟨v',hb,vb,gb,rb⟩ := vr.jets sm
  refine ⟨⟨L,P,U,V,A,B,sm,u,v',ha,hb,⟨?_,j,va,vb,ga,gb,ra,rb⟩⟩,raw,?_⟩
  · exact congrArg ((e i b).raw t) D.center
  filter_upwards [q.three_terms k hz,pr,hl,hr] with w red hp al ar
  let x := Tube.scaled p y w
  have top : ∑ j, q.term j x * (e i j).raw t (q.point j x) =
      P w + (A w * U w + B w * V w) := by
    have m : q.term b x = 1 := hp.2
    have u : q.point b x = Z w := hp.1
    calc
      _ = q.term b x * (e i b).raw t (q.point b x) +
          (q.term l x * (e i l).raw t (q.point l x) +
           q.term r x * (e i r).raw t (q.point r x)) :=
        red (fun j => (e i j).raw t (q.point j x))
      _ = _ := by
        rw [m,u,one_mul]
        exact congrArg (P w + ·) (congrArg₂ (· + ·) al.2 ar.2)
  have bot : q.mass x = 1 + (A w + B w) := by
    have b' : q.term b x = 1 := hp.2
    have s : q.mass x = q.term b x + (q.term l x + q.term r x) := by
      simpa only [mul_one] using red (fun _ => 1)
    exact s.trans (congrArg₂ (· + ·) b' (congrArg₂ (· + ·) al.1 ar.1))
  exact congrArg₂ (· / ·) top bot

variable (r : ProgramIdentities) (a : q.MirrorIdentities) (trace : Thermal.DiskTrace ν p q.res.lam)

theorem sector_adjusted : SectorScalars (q.adjusted r a trace) := by
  filter_upwards [interior_triangle,q.tile_interior 0] with z hz hi
  exact ⟨q.register_base Mirrors.T r.t hz hi,q.register_base Mirrors.E r.e hz hi⟩

theorem patches_adjusted (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z) :
    Patches (q.adjusted r a trace) := by
  refine ⟨meas,fun i => ⟨q.piecesT.meas i,?_⟩,fun i => ⟨q.piecesE.meas i,?_⟩⟩
  · exact q.scalar_germs r.t axesT_word a.t i
  · exact q.scalar_germs r.e axesE_word a.e i

#print axioms scalar_germs
#print axioms sector_adjusted
#print axioms patches_adjusted
end
end Bolza.Quasi.Surface.Layout
