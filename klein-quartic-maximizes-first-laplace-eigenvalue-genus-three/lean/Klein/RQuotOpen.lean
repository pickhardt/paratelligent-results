import RQuotLine
/-! Local openness in the topology induced by the line projector. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

open Filter
namespace LocalLine

theorem inverse_arc (h : ℂ → Triple) (hh : ∀ i, Jets.Hol (fun t => h t i))
    (ch : ∀ᶠ t in 𝓝 (0:ℂ), Cone (h t))
    (reg : regular (h 0) (velocity h 0)) :
    let x := ofCone (h 0) ch.self_of_nhds
    ∃ z : KleinCurve → ℂ, Tendsto z (𝓝 x) (𝓝 0) ∧
      ∀ᶠ t in 𝓝 x, ∃ e : Cone (h (z t)), ofCone _ e = t := by
  let x := ofCone (h 0) ch.self_of_nhds
  let f := select (h 0)
  have hf (i : Fin 3) : ContinuousAt (fun t => f t i) x :=
    (select_cont _ _).continuousAt
  have eq : f x = h 0 := through _ _
  obtain ⟨i,j,k,hi,d,hk,other⟩ :=
    ArcLift.coordinates (ArcLift.tangent h hh (ch.mono fun _ e => e.2)
      ch.self_of_nhds.1 reg)
  have ni : f x i ≠ 0 := by rw [eq]; exact hi
  let g := fun t => h t j / h t i
  let u := fun t => f t j / f t i
  have base : u x = g 0 := by simp only [u,g,eq]
  have deriv_ne : _root_.deriv g 0 ≠ 0 := by
    have m := ((hh j).differentiableAt.hasDerivAt.div
      (hh i).differentiableAt.hasDerivAt hi).deriv
    unfold g
    rw [m]
    exact div_ne_zero d (pow_ne_zero _ hi)
  obtain ⟨z,hz,ez,ratio⟩ := solve (x:=x) (g:=g) (u:=u) ((hh j).fun_div (hh i) hi)
    ((hf j).div (hf i) ni) base deriv_ne
  let r := fun t => f t i / h (z t) i
  have nz : h (z x) i ≠ 0 := by rw [ez];exact hi
  have cy (l : Fin 3) : ContinuousAt (fun t => h (z t) l) x :=
    ContinuousAt.comp (f := z) (g := fun v => h v l)
      (by rw [ez]; exact (hh l).continuousAt) hz
  have hr : ContinuousAt r x := (hf i).div (cy i) nz
  have er : r x = 1 := by simp only [r,ez,eq,div_self hi]
  have hn : kleinGrad (f x) k ≠ 0 := by rw [eq]; exact hk
  have tz : Tendsto z (𝓝 x) (𝓝 0) := by simpa only [ez] using hz.tendsto
  have in_f : ∀ᶠ t in 𝓝 x, ∃ e : Cone (f t), ofCone _ e = t := by
    filter_upwards [(hf i).eventually_ne ni] with t nt
    exact select_valid _ _ (fun a => nt (congrFun a i))
  have ec : ∀ᶠ t in 𝓝 x, f t = r t • h (z t) := by
    apply complete (g:=fun t => r t • h (z t)) hf (fun l => hr.mul (cy l))
      (by simp only [ez,er,one_smul,eq]) k hn
    · filter_upwards [in_f,tz.eventually ch] with t ht hy
      obtain ⟨e,_⟩ := ht
      rw [e.2,klein_smul,hy.2,mul_zero]
    · filter_upwards [ratio,(hf i).eventually_ne ni,(cy i).eventually_ne nz] with t e nx mx
      intro l hl
      rcases other l hl with rfl|rfl
      · exact (div_mul_cancel₀ _ mx).symm
      · have w := (div_eq_div_iff mx nx).mp e
        change f t l = f t i / h (z t) i * h (z t) l
        rw [div_mul_eq_mul_div,eq_div_iff mx]
        linear_combination -w
  refine ⟨z,tz,?_⟩
  filter_upwards [in_f,ec,tz.eventually ch,hr.eventually_ne (by rw [er];exact one_ne_zero)]
    with t e a ct nt
  obtain ⟨cf,et⟩ := e
  exact ⟨ct,((ofCone_eq cf ct).mpr ⟨r t,nt,a⟩).symm.trans et⟩

end LocalLine

theorem chart_open (U : Set KleinCurve)
    (localCharts : ∀ y ∈ U, ∃ h : ℂ → Triple,
      (∀ i, Jets.Hol (fun t => h t i)) ∧ regular (h 0) (velocity h 0) ∧
      (∃ hy : Cone (h 0), ofCone (h 0) hy = y) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), ∃ ht : Cone (h t), ofCone (h t) ht ∈ U) :
    IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨h,hh,reg,⟨c,rfl⟩,v⟩ := localCharts y hy
  obtain ⟨z,hz,e⟩ := LocalLine.inverse_arc h hh (v.mono fun _ m => m.choose) reg
  show ∀ᶠ t in 𝓝 (ofCone (h 0) c), t ∈ U
  filter_upwards [e,hz.eventually v] with t ht hv
  obtain ⟨_,q⟩ := ht
  exact q ▸ hv.choose_spec

#print axioms chart_open
end
end Klein.Stability.Tiles.Triangulation
