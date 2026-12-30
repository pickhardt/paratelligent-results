import RScalar

/-! # Scalar comparison using ordinary smooth modes

The only curvature calculation used here is the weak connection-Laplacian
formula for individual gradients on a closed curvature minus one surface.
The derivatives below are those of the original scalar functions, taken
in orthonormal frames on their disk charts. No equality involving a
completion or a chosen representative of a jet is assumed.
-/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Hurwitz DeckFrame Symmetry.Canonical ComplexColumn
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 37000
variable {u : UpperUniformization} {g : ℝ}

namespace Spectrum
variable (s : Spectrum u g)

def facePull (n : ℕ) (i : Atlas.Face) : ℂ → ℝ :=
  diskRead u (s.f n) ∘ DeckFrame.place i

def dOne (n : ℕ) (a : Bool) (x : Faces) : ℝ :=
  rgradient (s.facePull n x.1) x.2.val a

def dTwo (n : ℕ) (a b : Bool) (x : Faces) : ℝ :=
  rhessianAt (s.facePull n x.1) x.2.val a b

def dfPair (n m : ℕ) (x : Faces) : ℝ :=
  s.dOne n false x * s.dOne m false x + s.dOne n true x * s.dOne m true x

def hessPair (n m : ℕ) (x : Faces) : ℝ :=
  (s.dTwo n false false x * s.dTwo m false false x +
   s.dTwo n false true x * s.dTwo m false true x) +
  (s.dTwo n true false x * s.dTwo m true false x +
   s.dTwo n true true x * s.dTwo m true true x)

/-- Test ∇*∇ dfₙ = (λₙ + 1) dfₙ against dfₘ. -/
def GradientLaw : Prop := ∀ n m,
  (∫ x, s.hessPair n m x ∂μ) = (s.scalar.eigen n + 1) * ∫ x, s.dfPair n m x ∂μ

private theorem loc {f h : ℂ → ℝ} (a : Bool)
    (e : ∀ z, ‖z‖ < 0.4 → f z = h z) (z : ℂ) (hz : ‖z‖ < 0.4) :
    rpartialLine a f z = rpartialLine a h z := by
  have c : Continuous (fun t => ‖Jet.along z a t‖) := by
    unfold Jet.along
    fun_prop
  have d : ∀ᶠ t : ℝ in 𝓝 0, ‖Jet.along z a t‖ < 0.4 :=
    c.continuousAt.eventually (gt_mem_nhds (by simpa [Jet.along] using hz))
  unfold rpartialLine
  apply Filter.EventuallyEq.deriv_eq
  exact d.mono fun _ ht => e _ ht

theorem jetReads (a : ChamberGauss) (n : ℕ) :
    (∀ b, grad b (s.mode n).val =ᵐ[μ] s.dOne n b) ∧
    (∀ b c, hes b c (s.mode n).val =ᵐ[μ] s.dTwo n b c) := by
  obtain ⟨P,h,e⟩ := capped (s.smooth n)
  obtain ⟨w,j⟩ := smooth_jet P h
  have k (x : Faces) : ‖x.2.val‖ < 0.4 :=
    (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)
  have eq : s.mode n = w := by
    apply a.all.injective s.eigenbasis.dense_domain
    rw [show includeL (s.mode n) = s.cutBasis n from (s.represented n).choose_spec.1]
    apply Lp.ext
    filter_upwards [j.value,s.on_faces n] with x r t
    exact (r.trans ((e _ _ (k x)).trans t.symm)).symm
  have p (i : Atlas.Face) (z) (hz : ‖z‖ < 0.4) : P i z = s.facePull n i z := e i z hz
  rw [eq]
  constructor
  · intro b
    filter_upwards [j.first b] with x hx
    refine hx.trans ?_
    unfold dOne rgradient
    rw [loc b (p x.1) x.2.val (k x)]
  · intro b c
    filter_upwards [j.second b c] with x hx
    refine hx.trans ?_
    unfold dTwo rhessianAt
    rw [loc c (loc b (p x.1)) x.2.val (k x),loc false (p x.1) x.2.val (k x),
      loc true (p x.1) x.2.val (k x)]

def D1 (z w : Raw) : ℝ :=
  ⟪grad false z,grad false w⟫ + ⟪grad true z,grad true w⟫

def D2 (z w : Raw) : ℝ :=
  (⟪hes false false z,hes false false w⟫ + ⟪hes false true z,hes false true w⟫) +
  (⟪hes true false z,hes true false w⟫ + ⟪hes true true z,hes true true w⟫)

private theorem one_pair (a : ChamberGauss) (n m : ℕ) :
    D1 (s.mode n).val (s.mode m).val = ∫ x, s.dfPair n m x ∂μ := by
  have p := plus (pair (grad false (s.mode n).val) (grad false (s.mode m).val))
    (pair (grad true (s.mode n).val) (grad true (s.mode m).val))
  refine p.2.symm.trans (integral_congr_ae ?_)
  filter_upwards [(s.jetReads a n).1 false,(s.jetReads a m).1 false,
    (s.jetReads a n).1 true,(s.jetReads a m).1 true] with x h k r t
  simp only [dfPair,h,k,r,t]

private theorem two_pair (a : ChamberGauss) (n m : ℕ) :
    D2 (s.mode n).val (s.mode m).val = ∫ x, s.hessPair n m x ∂μ := by
  have p (b c : Bool) := pair (hes b c (s.mode n).val) (hes b c (s.mode m).val)
  have t := plus (plus (p false false) (p false true)) (plus (p true false) (p true true))
  refine t.2.symm.trans (integral_congr_ae ?_)
  have J (i : ℕ) := (s.jetReads a i).2
  filter_upwards [J n false false,J m false false,J n false true,J m false true,
    J n true false,J m true false,J n true true,J m true true] with x h1 h2 h3 h4 h5 h6 h7 h8
  simp only [hessPair,h1,h2,h3,h4,h5,h6,h7,h8]

def defect (z w : Raw) : ℝ :=
  D2 z w - (⟪delta z,delta w⟫ + D1 z w)

theorem modes (a : ChamberGauss) (h : s.GradientLaw) (n m : ℕ) :
    defect (s.mode n).val (s.mode m).val = 0 := by
  have e := a.all.laws.parts (s.mode m) (s.mode n)
  have hm : Matches (s.mode m).val := s.eigenbasis.global m
  have hn : Matches (s.mode n).val := s.eigenbasis.global n
  unfold Green at e
  rw [hm true,hn false,add_sub_cancel_right] at e
  have green : ⟪valL (s.mode n).val,delta (s.mode m).val⟫ =
      D1 (s.mode n).val (s.mode m).val := by
    unfold D1
    rw [real_inner_comm,← e,real_inner_comm (grad false (s.mode m).val),
      real_inner_comm (grad true (s.mode m).val)]
  have eq : delta (s.mode n).val = s.scalar.eigen n • valL (s.mode n).val :=
    s.eigenbasis.eigen n
  unfold defect
  rw [eq,real_inner_smul_left,green,s.one_pair a,s.two_pair a,h n m]
  ring


#print axioms modes
end Spectrum
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
