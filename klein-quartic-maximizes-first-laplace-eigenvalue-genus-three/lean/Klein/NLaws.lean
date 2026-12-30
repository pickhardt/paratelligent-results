import NJets

/-! # The integral laws on the closure of the regular fields
Regular invariant fields give a subspace of square integrable jets. Every law is
orthogonality to a fixed continuous coefficient, so it passes to the closure. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken WeakJet
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
variable (s : Frames)

/-! ### The space of regular jets -/

theorem local_add (ω η : Form) (x : Faces) : local_ s (fun z => ω z+η z) x = fun z => local_ s ω x z+local_ s η x z := by
  funext z; exact ContinuousLinearMap.add_comp _ _ _
theorem local_smul (r : ℝ) (ω : Form) (x : Faces) : local_ s (fun z => r • ω z) x = fun z => r • local_ s ω x z := by
  funext z; exact ContinuousLinearMap.smul_comp _ _ _

theorem pack_add {ω η : Form} (d : Smooth 1 ω) (e : Smooth 1 η) (x : Faces) :
    pack (flowOf s (fun z => ω z+η z) x) = pack (flowOf s ω x)+pack (flowOf s η x) := by
  have a := (local_smooth s d one_three x zero_in).differentiableAt le_rfl
  have b := (local_smooth s e one_three x zero_in).differentiableAt le_rfl
  funext i
  fin_cases i <;> simp [pack,flowOf,jet0,local_add,fderiv_add a b] <;> ring

theorem pack_smul {ω : Form} (r : ℝ) (d : Smooth 1 ω) (x : Faces) :
    pack (flowOf s (fun z => r • ω z) x) = r • pack (flowOf s ω x) := by
  have a := (local_smooth s d one_three x zero_in).differentiableAt le_rfl
  funext i
  fin_cases i <;> simp [pack,flowOf,jet0,local_smul,fderiv_const_smul a] <;> ring

theorem read_pack (w : WeakJet.Space) (x : Faces) : pack (read w x) = w x := by funext i; fin_cases i <;> rfl
theorem pack_inj {a b : Gauge.Flow} (h : pack a = pack b) : a = b := by
  have k (i : Fin 6) := congrFun h i
  cases a; cases b
  have := k 0; have := k 1; have := k 2; have := k 3; have := k 4; have := k 5
  simp_all [pack]

/-- The square integrable jets of regular invariant fields. -/
def regularTests : Submodule ℝ WeakJet.Space where
  carrier := {w | ∃ V, Invariant V ∧ Smooth 2 V ∧ read w =ᵐ[μ] flowOf s V}
  zero_mem' := by
    refine ⟨fun _ => 0,fun k _ z _ => ContinuousLinearMap.zero_comp _,fun z _ => contDiffAt_const,?_⟩
    filter_upwards [Lp.coeFn_zero Pack 2 μ] with x hx
    apply pack_inj
    rw [read_pack,hx]
    have : local_ s (fun _ => 0) x = fun _ => 0 := by funext z; exact ContinuousLinearMap.zero_comp _
    funext i
    fin_cases i <;> simp [pack,flowOf,jet0,this]
  add_mem' := by
    rintro a b ⟨V,hV,dV,eV⟩ ⟨W,hW,dW,eW⟩
    refine ⟨_,hV.add hW,dV.add dW,?_⟩
    filter_upwards [eV,eW,Lp.coeFn_add a b] with x h k l
    apply pack_inj
    rw [read_pack,l,pack_add s dV.weaken dW.weaken,←h,←k,read_pack,read_pack]; rfl
  smul_mem' := by
    rintro r a ⟨V,hV,dV,eV⟩
    refine ⟨_,hV.smul r,dV.smul r,?_⟩
    filter_upwards [eV,Lp.coeFn_smul r a] with x h l
    apply pack_inj
    rw [read_pack,l,pack_smul s r dV.weaken,←h,read_pack]; rfl

attribute [local instance] faces_full

/-- A continuous jet is square integrable. -/
def packed (c : Faces → Fin 6 → ℝ) (h : Continuous c) : C(Faces,Pack) :=
  ⟨fun x => (WithLp.equiv 2 _).symm (c x),(PiLp.continuous_equiv_symm 2 _).comp h⟩
def element (c : Faces → Fin 6 → ℝ) (h : Continuous c) : WeakJet.Space := ContinuousMap.toLp 2 μ ℝ (packed c h)
theorem element_ae (c : Faces → Fin 6 → ℝ) (h : Continuous c) : element c h =ᵐ[μ] fun x => (WithLp.equiv 2 _).symm (c x) :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (packed c h)

theorem regular_mem {V : Form} (h : Invariant V) (d : Smooth 2 V) : ∃ w ∈ regularTests s, read w =ᵐ[μ] flowOf s V := by
  have e : read (element _ (flow_cont s d.weaken)) =ᵐ[μ] flowOf s V := by
    filter_upwards [element_ae _ (flow_cont s d.weaken)] with x hx
    apply pack_inj
    rw [read_pack,hx]; rfl
  exact ⟨_,⟨V,h,d,e⟩,e⟩

/-- A linear condition with continuous coefficients extends to the closure. -/
theorem closing (c : Faces → Fin 6 → ℝ) (hc : Continuous c)
    (h : ∀ V, Invariant V → Smooth 2 V → (∫ x, ∑ i, c x i*pack (flowOf s V x) i ∂μ) = 0)
    (v : (regularTests s).topologicalClosure) :
    Integrable (fun x => ∑ i, c x i*pack (read v x) i) μ ∧ (∫ x, ∑ i, c x i*pack (read v x) i ∂μ) = 0 := by
  have e (w : WeakJet.Space) : (fun x => ⟪element c hc x,w x⟫) =ᵐ[μ] fun x => ∑ i, c x i*pack (read w x) i := by
    filter_upwards [element_ae c hc] with x hx
    rw [hx,PiLp.inner_apply,read_pack]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have cl : IsClosed {w : WeakJet.Space | ⟪element c hc,w⟫ = 0} := isClosed_eq (by fun_prop) continuous_const
  have z : ⟪element c hc,v.val⟫ = 0 := by
    refine closure_minimal (s:=(regularTests s : Set WeakJet.Space)) ?_ cl v.property
    rintro w ⟨V,hV,dV,eV⟩
    change ⟪element c hc,w⟫ = 0
    rw [L2.inner_def,integral_congr_ae (e w),←h V hV dV]
    refine integral_congr_ae ?_
    filter_upwards [eV] with x hx
    rw [hx]
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) (element c hc) v.val).congr (e v),?_⟩
  rw [←integral_congr_ae (e v),←L2.inner_def]; exact z

/-! ### Jets of functions -/

def value (f : ℂ → ℝ) (x : Faces) : ℝ := f (place x.1 x.2.val)

theorem value_cont {f : ℂ → ℝ} (d : Regular 1 f) : Continuous (value f) := by
  refine continuous_prod_of_discrete_left.mpr fun i => continuous_iff_continuousAt.mpr fun z => ?_
  exact ((d _ (place_in i z.property.1)).continuousAt.comp (place_smooth i z.property.1).continuousAt).comp
    continuous_subtype_val.continuousAt

/-- Stokes' theorem for the product of a function and a form, in the chosen frames. -/
theorem stokes_product (gauss : ChamberGauss) {f : ℂ → ℝ} {ω : Form} (p : Periodic f) (df : Regular 1 f) (h : Invariant ω) (d : Smooth 1 ω) :
    (∫ x : Faces, value f x*((flowOf s ω x).xx+(flowOf s ω x).yy)+
      ((flowOf s (fderiv ℝ f) x).x*(flowOf s ω x).x+(flowOf s (fderiv ℝ f) x).y*(flowOf s ω x).y) ∂μ) = 0 := by
  rw [←stokes gauss (h.times p) (Smooth.times df d)]
  exact integral_congr_ae (.of_forall fun x => (div_product s df d x).symm)

variable {f k : ℂ → ℝ} (gauss : ChamberGauss) (pf : Periodic f) (pk : Periodic k) (df : Regular 2 f) (dk : Regular 2 k)

theorem comp_cont {ω : Form} (d : Smooth 1 ω) (i : Fin 6) : Continuous fun x => pack (flowOf s ω x) i := (continuous_apply i).comp (flow_cont s d)

include gauss pf df
theorem adjoint_real (v : (regularTests s).topologicalClosure) :
    (∫ x, value f x*((read v x).xx+(read v x).yy)+((flowOf s (fderiv ℝ f) x).x*(read v x).x+(flowOf s (fderiv ℝ f) x).y*(read v x).y) ∂μ) = 0 := by
  have F := comp_cont s df.grad
  have c := value_cont df.weaken
  have := (closing s (fun x => ![(flowOf s (fderiv ℝ f) x).x,(flowOf s (fderiv ℝ f) x).y,value f x,0,0,value f x])
    (continuous_pi fun i => by fin_cases i <;> first | exact F 0 | exact F 1 | exact c | exact continuous_const) (fun V h d => ?_) v).2
  · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) this
    simp [Fin.sum_univ_succ,pack]; ring
  · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (stokes_product s gauss pf df.weaken h d.weaken)
    simp [Fin.sum_univ_succ,pack]; ring

include pk dk
theorem val_real (v : (regularTests s).topologicalClosure) :
    let F := fun x => (read v x).x*((flowOf s (fderiv ℝ f) x).x*value k x+value f x*(flowOf s (fderiv ℝ k) x).x)+
      (read v x).y*((flowOf s (fderiv ℝ f) x).y*value k x+value f x*(flowOf s (fderiv ℝ k) x).y)+
      ((read v x).xx+(read v x).yy)*(value f x*value k x)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0 := by
  have F := comp_cont s df.grad
  have K := comp_cont s dk.grad
  have cf := value_cont df.weaken
  have ck := value_cont dk.weaken
  have a := closing s (fun x => ![(flowOf s (fderiv ℝ f) x).x*value k x+value f x*(flowOf s (fderiv ℝ k) x).x,
      (flowOf s (fderiv ℝ f) x).y*value k x+value f x*(flowOf s (fderiv ℝ k) x).y,value f x*value k x,0,0,value f x*value k x])
    (continuous_pi fun i => by
      fin_cases i <;> first | exact ((F 0).mul ck).add (cf.mul (K 0)) | exact ((F 1).mul ck).add (cf.mul (K 1)) | exact cf.mul ck | exact continuous_const)
    (fun V h d => ?_) v
  · intro G
    refine ⟨a.1.congr (.of_forall fun x => ?_),Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) a.2⟩ <;>
      (simp [G,Fin.sum_univ_succ,pack]; ring)
  · have p : Periodic (fun z => f z*k z) := fun m hm z hz => by simp only [pf m hm z hz,pk m hm z hz]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (stokes_product s gauss p (df.weaken.mul dk.weaken) h d.weaken)
    have m := flow_mul s df.weaken dk.weaken x
    simp only [m.1,m.2]
    simp [Fin.sum_univ_succ,pack,value]; ring

theorem grad_real (v : (regularTests s).topologicalClosure) :
    let a := flowOf s (fderiv ℝ f); let b := flowOf s (fderiv ℝ k)
    let F := fun x => (read v x).x*((a x).xx*(b x).x+(a x).xy*(b x).y+(a x).x*(b x).xx+(a x).y*(b x).xy)+
      (read v x).y*((a x).xy*(b x).x+(a x).yy*(b x).y+(a x).x*(b x).xy+(a x).y*(b x).yy)+
      ((read v x).xx+(read v x).yy)*((a x).x*(b x).x+(a x).y*(b x).y)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0 := by
  have F := comp_cont s df.grad
  have K := comp_cont s dk.grad
  let a := flowOf s (fderiv ℝ f)
  let b := flowOf s (fderiv ℝ k)
  have t : Continuous fun x => (a x).x*(b x).x+(a x).y*(b x).y := ((F 0).mul (K 0)).add ((F 1).mul (K 1))
  have q := closing s (fun x => ![(a x).xx*(b x).x+(a x).xy*(b x).y+(a x).x*(b x).xx+(a x).y*(b x).xy,
      (a x).xy*(b x).x+(a x).yy*(b x).y+(a x).x*(b x).xy+(a x).y*(b x).yy,(a x).x*(b x).x+(a x).y*(b x).y,0,0,(a x).x*(b x).x+(a x).y*(b x).y])
    (continuous_pi fun i => by
      fin_cases i <;> first
        | exact ((((F 2).mul (K 0)).add ((F 3).mul (K 1))).add ((F 0).mul (K 2))).add ((F 1).mul (K 3))
        | exact ((((F 3).mul (K 0)).add ((F 5).mul (K 1))).add ((F 0).mul (K 3))).add ((F 1).mul (K 5))
        | exact t | exact continuous_const)
    (fun V h d => ?_) v
  · intro a' b' G
    refine ⟨q.1.congr (.of_forall fun x => ?_),Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) q.2⟩ <;>
      (simp [G,Fin.sum_univ_succ,pack]; ring)
  · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (stokes_product s gauss ((pf.grad df.weaken).pair (pk.grad dk.weaken))
      (df.grad.pair dk.grad) h d.weaken)
    have m := flow_pair s df.grad dk.grad x
    simp only [m.1,m.2,←flow_symm s df x,←flow_symm s dk x,value,pair_place s]
    simp [Fin.sum_univ_succ,pack,a,b]; ring

theorem green_real (v : (regularTests s).topologicalClosure) :
    let a := flowOf s (fderiv ℝ f); let b := flowOf s (fderiv ℝ k)
    let F := fun x => let w := read v x
      (w.xx*(a x).x+w.xy*(a x).y+w.x*(a x).xx+w.y*(a x).xy)*(b x).x+
      (w.yx*(a x).x+w.yy*(a x).y+w.x*(a x).xy+w.y*(a x).yy)*(b x).y+
      (w.x*(a x).x+w.y*(a x).y)*((b x).xx+(b x).yy)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 0 := by
  have F := comp_cont s df.grad
  have K := comp_cont s dk.grad
  let a := flowOf s (fderiv ℝ f)
  let b := flowOf s (fderiv ℝ k)
  have t : Continuous fun x => (b x).xx+(b x).yy := (K 2).add (K 5)
  have q := closing s (fun x => ![(a x).xx*(b x).x+(a x).xy*(b x).y+(a x).x*((b x).xx+(b x).yy),
      (a x).xy*(b x).x+(a x).yy*(b x).y+(a x).y*((b x).xx+(b x).yy),(a x).x*(b x).x,(a x).y*(b x).x,(a x).x*(b x).y,(a x).y*(b x).y])
    (continuous_pi fun i => by
      fin_cases i
      · exact (((F 2).mul (K 0)).add ((F 3).mul (K 1))).add ((F 0).mul t)
      · exact (((F 3).mul (K 0)).add ((F 5).mul (K 1))).add ((F 1).mul t)
      · exact (F 0).mul (K 0)
      · exact (F 1).mul (K 0)
      · exact (F 0).mul (K 1)
      · exact (F 1).mul (K 1))
    (fun V h d => ?_) v
  · intro a' b' G
    refine ⟨q.1.congr (.of_forall fun x => ?_),Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) q.2⟩ <;>
      (simp [G,Fin.sum_univ_succ,pack]; ring)
  · refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (stokes_product s gauss (h.pair (pf.grad df.weaken))
      (d.weaken.pair df.grad) (pk.grad dk.weaken) dk.grad)
    have m := flow_pair s d.weaken df.grad x
    simp only [m.1,m.2,←flow_symm s df x,value,pair_place s]
    simp [Fin.sum_univ_succ,pack,a,b]; ring

omit pf pk df dk in
theorem bochner_on : BochnerOn (regularTests s) := by
  rintro w ⟨V,h,d,e⟩
  have z := bochner_integral s gauss h d
  have i0 := L2.integrable_inner (𝕜:=ℝ) w w
  have i1 := L2.integrable_inner (𝕜:=ℝ) (div w) (div w)
  have i2 := L2.integrable_inner (𝕜:=ℝ) (WeakJet.curl w) (WeakJet.curl w)
  have i3 := L2.integrable_inner (𝕜:=ℝ) (X w) (X w)
  have i4 := L2.integrable_inner (𝕜:=ℝ) (Y w) (Y w)
  have t : (∫ x, ((⟪div w x,div w x⟫+⟪WeakJet.curl w x,WeakJet.curl w x⟫)+2*(⟪X w x,X w x⟫+⟪Y w x,Y w x⟫))-⟪w x,w x⟫ ∂μ) = 0 := by
    rw [←z]
    refine integral_congr_ae ?_
    filter_upwards [e,X_ae w,Y_ae w,div_ae w,curl_ae w] with x h1 h2 h3 h4 h5
    rw [h2,h3,h4,h5,←h1,PiLp.inner_apply]
    simp [Fin.sum_univ_succ,defectOf,WeakJet.read]; ring
  rw [integral_sub ((i1.add'' i2).add'' ((i3.add'' i4).const_mul 2)) i0,integral_add (i1.add'' i2) ((i3.add'' i4).const_mul 2),
    integral_add i1 i2,integral_const_mul,integral_add i3 i4] at t
  simp only [L2.inner_def]
  linarith only [t]

#print axioms bochner_on
#print axioms green_real
#print axioms grad_real
#print axioms val_real
#print axioms adjoint_real
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
