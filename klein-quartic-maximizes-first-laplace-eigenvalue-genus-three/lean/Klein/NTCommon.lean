import NTBanks
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : Calculus H} {g : ℝ} {model : Model μ ν c g}

namespace Charts
variable (d : Charts model)

theorem glue (w : H) (hw : c.global w) (eig : c.lap w = g • c.u w)
    (a : Column.G) (ha : a ∈ Column.group) (s : Wall)
    (hd : a.times (side s) ∈ Column.group)
    (n : Bool) (i : Fin 8) (y : ℝ) (hy : |y| ≤ 1) :
    deriv ((fun z => d.lift w a z i) ∘ along (pt s y) (unitDir s n y)) 0 =
      (if n then -1 else (1:ℂ)) *
      deriv ((fun z => d.lift w (a.times (side s)) z i) ∘ along (pt s y) (unitDir s n y)) 0 := by
  let z := pt s y
  let v := unitDir s n y
  have r : ‖z‖ < 1 := (Tiles.Atlas.radius s y hy).trans_lt (by norm_num)
  have e := transport s y n
  let U := fun z => d.lift w (a.times (side s)) z i
  have h : DifferentiableAt ℝ U z := d.smooth w hw eig _ hd i z r
  have p : HasDerivAt (along z v) v 0 := Jet.affine _ _
  have q : along z v 0 = z := by simp [along]
  have k : (change s ∘ along z v) 0 = z := by rw [Function.comp_apply,q]; exact e.1
  have m := (show HasFDerivAt U (fderiv ℝ U z) ((change s ∘ along z v) 0) by rw [k]; exact h.hasFDerivAt).comp_hasDerivAt 0 e.2
  have u := (show HasFDerivAt U (fderiv ℝ U z) (along z v 0) by rw [q]; exact h.hasFDerivAt).comp_hasDerivAt 0 p
  have eq : (fun t => d.lift w a (along z v t) i) =ᶠ[𝓝 0] U ∘ change s ∘ along z v := by
    have ne : ‖along z v 0‖ < 1 := q.symm ▸ r
    filter_upwards [p.continuousAt.norm.eventually (gt_mem_nhds ne)] with t ht
    exact d.descent w hw eig a ha s i _ ht
  change deriv (fun t => d.lift w a (along z v t) i) 0 =
    (if n then -1 else (1:ℂ)) * deriv (U ∘ along z v) 0
  rw [(m.congr_of_eventuallyEq eq).deriv,u.deriv]
  cases n <;> simp [reflectDir,v]

theorem common (w : H) (hw : c.global w) (eig : c.lap w = g • c.u w)
    (b : ℕ) (hb : b ∈ range 36) (k : ℕ) (hk : k ∈ range 36) (o : opposite b k)
    (n : Bool) (i : ℕ) (_hi : i < 8) (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    d.read w b n i y = d.read w k n i y := by
  obtain ⟨u,a,sg⟩ := valid b hb
  have eq : wallAt k = wallAt b := Fin.ext (((valid k hk).1.trans o.1).trans u.symm)
  have hd : (tile b).2.times (side (wallAt b)) ∈ Column.group := by
    rw [u,← o.2]
    exact (valid k hk).2.1
  have h := d.glue w hw eig _ a _ hd n ⟨i%8,Nat.mod_lt _ (by decide)⟩ y (abs_le.mpr hy)
  rw [u,← o.2] at h
  rw [read,observe,observe,eq,h]
  have e : orient (tile k).2 = -orient (tile b).2 := by
    rw [orient,orient,o.2,sg]
    cases (tile b).2.sign <;> simp
  cases n <;> simp [sign,e]

#print axioms common
end Charts
end Glass
end
end Klein.Stability

