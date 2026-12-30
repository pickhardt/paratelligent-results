import FifteenInput

/-! # Building the projective input on a single genus-two curve

The three numerical arguments of Projective are defined by this
curve's own pair of unit-frame jets. In particular no separate
identification of holomorphic weights and geometric moments occurs
in the statement of the theorem.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory Filter Topology
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 14000

structure Surface (X : Geo.Moduli) (d : ℝ) where
  Y : Geo.Quintic
  surface : Y.moduli = X
  b : ℂ
  c : ℂ
  l : ℂ
  e : ℂ
  fiber : Y.f = (Quintic.mk b c l e 0 0 0).eval
  roots : ∀ z, Y.f z = 0 → ‖z‖ ≤ 1
  unitRoot : ∃ z, ‖z‖ = 1 ∧ Y.f z = 0
  ν : Measure Y.Curve
  prob : IsProbabilityMeasure ν
  diffuse : NoAtoms ν
  P : JetPair ν
  unitFrame : ∀ j x, P.w j x = 1
  normalized : ∀ α, (∫ x, ‖P.u α 0 x‖ ^ 2 ∂ν) = 1
  expansion : Expansion P d
  area : AreaLaw P
  A : Frame
  C : Change
  compatible : Compatible A C
  norm : ∀ x : Pair ℂ, mass (C x) =
    (∫ z : ℂ, ‖x false + x true*z‖^2 / ‖Y.f z‖)/(2*Real.pi)
  T : Polynomial ℂ
  degree : T.natDegree ≤ 8
  infinity : T.coeff 8 = (3/8:ℂ)
  finite : ∀ x, Y.f x = 0 → T.eval x = (3/8:ℂ) * (deriv Y.f x)^2
  jets : LocalJets P A T

namespace Surface
variable {X : Geo.Moduli} {d : ℝ} (s : Surface X d)

theorem mean : (∫ x, s.P.U x ∂s.ν) = 2 :=
  s.P.mean_of_normalized s.normalized

theorem caps (high : 3.838886 ≤ d) :
    (∫ x, (s.P.U x-2)^2 ∂s.ν) < 0.005526739 ∧
      (s.P.third/0.102803)^2 + (s.P.fifth/7.809937)^2 < 1 := by
  letI := s.prob
  exact s.expansion.caps high s.normalized

def Represents (R : Bin₂) (S : Bin₄) : Prop :=
  ∀ (z : Pair ℂ) (x : ℂ), monic s.C z true = monic s.C z false * x →
    ∀ (Γ y : ℂ → ℂ), AnalyticAt ℂ Γ x → AnalyticAt ℂ y x → y x ≠ 0 →
    (∀ᶠ w in 𝓝 x, y w ^ 2 = s.Y.f w) →
    (∀ᶠ w in 𝓝 x, s.Y.f w ^ 2 * (deriv Γ w - Γ w ^ 2/2) = s.T.eval w) →
    R.poly (z false) (z true) = (monic s.C z false)^2 * (s.Y.f x^2 * Bracket.localBracket Γ y 3 x) ∧
    S.poly (z false) (z true) = (monic s.C z false)^4 * (s.Y.f x^3 * Bracket.localBracket Γ y 5 x)

theorem brackets {R : Bin₂} {S : Bin₄} (r : s.Represents R S) :
    ∀ᵐ p ∂s.ν,
      2 * B 3 s.P.u 0 1 p = B 1 s.P.u 0 1 p * R.poly (s.P.u 0 0 p) (s.P.u 1 0 p) ∧
      2 * B 5 s.P.u 0 1 p = B 1 s.P.u 0 1 p * S.poly (s.P.u 0 0 p) (s.P.u 1 0 p) := by
  letI := s.diffuse
  filter_upwards [regular_ae s.ν] with p hp
  obtain ⟨z,w,h,ne,rfl⟩ := hp
  obtain ⟨Γ,y,t,hw,hΓ,hy,branch,conn,j⟩ := s.jets z w h ne
  have ny := hw.trans_ne ne
  have cv := basis_conversion s.P s.A s.C s.compatible j
  have id : monic s.C (liftAt s.P (s.Y.aff (z,w))) true =
      monic s.C (liftAt s.P (s.Y.aff (z,w))) false * z := by
    rw [cv]
    simp [vec, div_mul_eq_mul_div]
  have q := r _ z id Γ y hΓ hy ny branch conn
  rw [cv, ← branch.self_of_nhds, ← pow_mul, ← pow_mul (y z)] at q
  exact wronskian hy ny j q.1 q.2

theorem projective (hd : ∀ x, 0 < s.P.U x ∧ s.P.rho x ≤ 2.74) :
    Nonempty (Projective X s.P.third s.P.fifth (6*s.P.H 0-4)) := by
  letI := s.prob
  obtain ⟨R,S,r⟩ := forms_exist s.Y _ s.fiber s.T s.degree s.infinity s.finite s.C
  obtain ⟨m,a,b,h,k⟩ := s.P.norms R S s.mean hd
    (s.area.sphere fun x => (hd x).1) s.unitFrame (s.brackets r)
  refine ⟨⟨m,s.b,s.c,s.l,s.e,s.Y,s.fiber,s.surface,s.roots,s.unitRoot,s.T,s.degree,
    s.infinity,s.finite,s.C,s.compatible.onto,s.norm,R,S,a,b,h,k,?_⟩⟩
  intro z hz
  let x := monic s.C z true / monic s.C z false
  dsimp only
  intro hx
  have hs : ∃ w : ℂ, w^2 = s.Y.f x := ⟨_,Complex.cpow_nat_inv_pow _ (n := 2) (by decide)⟩
  obtain ⟨w,hsq⟩ := hs
  have ne : w ≠ 0 := by
    intro h
    apply hx
    exact hsq.symm.trans (by rw [h]; norm_num)
  obtain ⟨Γ,y,t,hw,hΓ,hy,branch,conn,_⟩ := s.jets _ _ hsq ne
  exact ⟨Γ,y,hΓ,hy,branch,conn,r z x (mul_div_cancel₀ _ hz).symm Γ y hΓ hy
    (hw.trans_ne ne) branch conn⟩

#print axioms brackets
#print axioms projective
end Surface
end
end Bolza.Crossing
