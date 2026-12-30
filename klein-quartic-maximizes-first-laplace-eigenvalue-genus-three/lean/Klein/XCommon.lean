import XSelect
import XLiftField

/-! # What the selected banks read

For a global mode, descent identifies the two directional derivatives
up to reversal of the normal. Orienting the normal by the sign of the
tile cancels this reversal. The same convention gives the prescribed
finite column on the trial field. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Atlas Gallery Finset Topology
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000

def chartRead (P : Field) : Readout := fun b n i y =>
  if hb : b < 36 then
    Glass.sign b n * _root_.deriv
      ((fun z => P (faceOf ⟨b,hb⟩) z ⟨i%8,Nat.mod_lt _ (by decide)⟩) ∘
        Atlas.along (pt (Glass.wallAt b) y) (unitDir (Glass.wallAt b) n y)) 0
  else 0

def Reads (D : Readout) (P : Field) : Prop :=
  ∀ b ∈ range 36, ∀ n : Bool, ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1,
    D b n i y = chartRead P b n i y

theorem chart_glue {P : Field} (c : ChartSmooth P) (d : ChartDescent P)
    (a : Face) (s : Wall) (n : Bool) (i : Fin 8) (y : ℝ) (hy : |y| ≤ 1) :
    _root_.deriv ((fun z => P a z i) ∘ along (pt s y) (unitDir s n y)) 0 =
      (if n then -1 else (1:ℂ)) *
      _root_.deriv ((fun z => P (reflect false s a) z i) ∘ along (pt s y) (unitDir s n y)) 0 := by
  let z := pt s y
  let v := unitDir s n y
  have r : ‖z‖ < 1 := (Atlas.radius s y hy).trans_lt (by norm_num)
  have e := Glass.transport s y n
  let U := fun z => P (reflect false s a) z i
  have h : DifferentiableAt ℝ U z := by
    let p := (PiLp.proj 2 (fun _ : Fin 8 => ℂ) i : Vec →L[ℂ] ℂ).restrictScalars ℝ
    exact p.differentiableAt.comp z
      ((c.at_point (reflect false s a) r).differentiableAt (by norm_num))
  have p : HasDerivAt (along z v) v 0 := Jet.affine _ _
  have q : along z v 0 = z := by simp [along]
  have k : (Glass.change s ∘ along z v) 0 = z := by rw [Function.comp_apply,q]; exact e.1
  have m := (show HasFDerivAt U (fderiv ℝ U z) ((Glass.change s ∘ along z v) 0) by
    rw [k]; exact h.hasFDerivAt).comp_hasDerivAt 0 e.2
  have u := (show HasFDerivAt U (fderiv ℝ U z) (along z v 0) by
    rw [q]; exact h.hasFDerivAt).comp_hasDerivAt 0 p
  have eq : (fun t => P a (along z v t) i) =ᶠ[𝓝 0] U ∘ Glass.change s ∘ along z v := by
    have ne : ‖along z v 0‖ < 1 := q.symm ▸ r
    filter_upwards [p.continuousAt.norm.eventually (gt_mem_nhds ne)] with t ht
    exact congrArg (fun w : Vec => w i) (d.forward a s ht)
  change _root_.deriv (fun t => P a (along z v t) i) 0 =
    (if n then -1 else (1:ℂ)) * _root_.deriv (U ∘ along z v) 0
  rw [(m.congr_of_eventuallyEq eq).deriv,u.deriv]
  cases n <;> simp [Glass.reflectDir,v]

theorem face_mate (b k : Fin 36) (o : Gallery.opposite b k) :
    reflect false (Glass.wallAt b) (faceOf b) = faceOf k := by
  apply Fin.ext
  rw [← encode,← encode (faceOf k),crossing]
  change Atlas.index ((Atlas.rep (faceOf b)).times (Column.side (Glass.wallAt b))) = _
  rw [faceOf_rep,faceOf_rep,(Glass.valid b (mem_range.mpr b.isLt)).1,o.2]

theorem chart_common {P : Field} {D : Readout} (c : ChartSmooth P) (d : ChartDescent P)
    (r : Reads D P) (b : ℕ) (hb : b ∈ range 36) (k : ℕ) (hk : k ∈ range 36)
    (o : Gallery.opposite b k) (n : Bool) (i : ℕ) (hi : i < 8)
    (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    D b n i y = D k n i y := by
  obtain ⟨u,_,sg⟩ := Glass.valid b hb
  have eq : Glass.wallAt k = Glass.wallAt b :=
    Fin.ext (((Glass.valid k hk).1.trans o.1).trans u.symm)
  have h := chart_glue c d (faceOf ⟨b,mem_range.mp hb⟩) (Glass.wallAt b)
    n ⟨i%8,Nat.mod_lt _ (by decide)⟩ y (abs_le.mpr hy)
  rw [face_mate ⟨b,mem_range.mp hb⟩ ⟨k,mem_range.mp hk⟩ o] at h
  rw [r b hb n i hi y hy,r k hk n i hi y hy,chartRead,dif_pos (mem_range.mp hb),chartRead,
    dif_pos (mem_range.mp hk),eq,h]
  have e : orient (tile k).2 = -orient (tile b).2 := by
    rw [orient,orient,o.2,sg]
    cases (tile b).2.sign <;> simp
  cases n <;> simp [Glass.sign,e]

private theorem trial_at (b : Fin 36) (a : (tile b).2 ∈ Column.group) (z : ℂ) :
    trialField (faceOf b) z = Atlas.U (tile b).2 a (F z) := by
  revert a
  rw [← faceOf_rep b]
  intro
  rfl

theorem chart_entry (b : ℕ) (hb : b ∈ range 36) (i : ℕ) (hi : i < 8) (y : ℝ) (n : Bool) :
    chartRead trialField b n i y = Glass.sign b n * (phase (tile b).2 i * raw b n i y) := by
  obtain ⟨w,a,_⟩ := Glass.valid b hb
  let k : Fin 8 := ⟨i,hi⟩
  let v := (perm _ a).symm k
  have eq : (⟨i%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = k := Fin.ext (Nat.mod_eq_of_lt hi)
  have e : (fun z => trialField (faceOf ⟨b,mem_range.mp hb⟩) z k) =
      fun z => phase (tile b).2 i * F z v := by
    funext z
    rw [trial_at _ a]
    rfl
  rw [chartRead,dif_pos (mem_range.mp hb),eq,e]
  have h := (Atlas.derivative n (Glass.wallAt b) y v).const_mul (phase (tile b).2 i)
  rw [Function.comp_def,h.deriv]
  unfold Atlas.read
  rw [w]
  rfl

theorem chart_finite {D : Readout} (r : Reads D trialField) : Gallery.Transport D where
  tangent b hb i hi y hy := by
    rw [r b hb false i hi y hy,chart_entry b hb i hi y false]
    simp [Glass.sign]
  normal b hb i hi y hy := by
    rw [r b hb true i hi y hy,chart_entry b hb i hi y true]
    simp [Glass.sign,mul_assoc]

#print axioms chart_common
#print axioms chart_finite
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
