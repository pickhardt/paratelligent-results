import RadialGlue
import IntegralBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Bolza
open Finset
noncomputable section
set_option maxHeartbeats 4000000

def center : ℝ := 3.8388872588421893527993078
def heat (x : ℝ) := Real.exp (-(0.35*x))

private theorem quarter (a b c : ℝ) (h : Real.exp (0.35*a/4) ≤ b)
    (hc : c ≤ 1/b^4) : c ≤ heat a := by
  have p := Real.exp_pos (0.35*a/4)
  unfold heat
  rw [Real.exp_neg, ← one_div, show 0.35*a = (↑(4:ℕ):ℝ)*(0.35*a/4) by push_cast; ring,
    Real.exp_nat_mul]
  exact hc.trans (one_div_le_one_div_of_le (pow_pos p _) (pow_le_pow_left₀ p.le h 4))

theorem heatRates : 0.26089 ≤ heat 3.838889 ∧ 0.15354 ≤ heat 5.35361 ∧
    0.05572 ≤ heat 8.24956 ∧ 0.122 ≤ heat 6 := by
  refine ⟨quarter _ 1.39921 _ ?_ (by norm_num), quarter _ 1.59751 _ ?_ (by norm_num),
    quarter _ 2.05821 _ ?_ (by norm_num), quarter _ 1.69046 _ ?_ (by norm_num)⟩
  all_goals
    apply le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Index the positive spectrum with multiplicities from zero. The heat
bound is for finite subsums and includes the constant mode separately. -/
structure HeatData (gap : ℝ) where
  lam : ℕ → ℝ
  first : lam 0 = gap
  budget : ∀ s : Finset ℕ, 1 + ∑ i ∈ s, heat (lam i) < 2.621
  a : Finset ℕ
  b : Finset ℕ
  c : Finset ℕ
  ab : Disjoint a b
  abc : Disjoint (a ∪ b) c
  sizes : a.card = 3 ∧ b.card = 4 ∧ c.card = 2
  modesA : ∀ i ∈ a, |lam i - center| ≤ 0.0000005
  modesB : ∀ i ∈ b, |lam i - 5.3536013411889699167003161| ≤ 0.000003
  modesC : ∀ i ∈ c, |lam i - 8.2495548152006576577748647| ≤ 0.000003

private theorem band (s : Finset ℕ) (f : ℕ → ℝ) {u v : ℝ}
    (hu : v ≤ heat u) (h : ∀ i ∈ s, f i ≤ u) :
    (s.card : ℝ)*v ≤ ∑ i ∈ s, heat (f i) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  exact hu.trans (Real.exp_le_exp.mpr (by linarith [h i hi]))

theorem HeatData.exhaust {g : ℝ} (d : HeatData g) (j : ℕ)
    (hj : d.lam j ≤ 6) : j ∈ (d.a ∪ d.b) ∪ d.c := by
  by_contra out
  obtain ⟨ha,hb,hc,he⟩ := heatRates
  have a := band d.a d.lam ha (by
    intro i hi
    have h := (abs_le.mp (d.modesA i hi)).2
    unfold center at h
    linarith)
  have b := band d.b d.lam hb (by intro i hi; linarith [(abs_le.mp (d.modesB i hi)).2])
  have c := band d.c d.lam hc (by intro i hi; linarith [(abs_le.mp (d.modesC i hi)).2])
  have e : 0.122 ≤ heat (d.lam j) := he.trans (Real.exp_le_exp.mpr (by linarith))
  have h := d.budget (insert j ((d.a ∪ d.b) ∪ d.c))
  rw [sum_insert out, sum_union d.abc, sum_union d.ab] at h
  rw [d.sizes.1] at a
  rw [d.sizes.2.1] at b
  rw [d.sizes.2.2] at c
  norm_num at a b c
  linarith only [a,b,c,e,h]

theorem HeatData.enclosure {g : ℝ} (d : HeatData g) : center - 5/10000000 ≤ g := by
  rw [← d.first]
  by_cases h : d.lam 0 ≤ 6
  · rcases mem_union.mp (d.exhaust 0 h) with ab | c
    · rcases mem_union.mp ab with a | b
      · linarith [(abs_le.mp (d.modesA 0 a)).1]
      · unfold center; linarith [(abs_le.mp (d.modesB 0 b)).1]
    · unfold center; linarith [(abs_le.mp (d.modesC 0 c)).1]
  · unfold center; linarith

/-- Unglued component norms computed from the triangle integrals. -/
def Radial.Family.componentNorm : Radial.Family → ℝ
  | .T => Cub.nf
  | .U => Cub.nu
  | .E => Cub.nh

/-- Match the dimensions, centres and lower bounds for the component norms
to the finite polynomial data. The three instances discharge all numerical
conditions here. -/
class ModeData (d : ℕ) (c n D : ℝ) where
  tile : Radial.Family
  size : tile.entries.length = d
  parameter : Radial.eigen tile.idx = c
  component : n ≤ tile.componentNorm
  tolerance : 0.000000001 ≤ n
  gluing : Real.sqrt (4*Real.pi)*|D| ≤ 0.000000001

private theorem gluingLoss {D : ℝ} (h : |D| ≤ 0.00000000001) :
    Real.sqrt (4*Real.pi)*|D| ≤ 0.000000001 := by
  have a : Real.sqrt (4*Real.pi) ≤ 4 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith only [Real.pi_lt_d4]
  exact (mul_le_mul a h (abs_nonneg D) (by norm_num)).trans (by norm_num)

instance : ModeData 3 center 0.39 0.000000000004 :=
  ⟨.T,rfl,by norm_num [Radial.eigen, Radial.Family.idx,Radial.lT,Radial.scaleL,center],
   Cub.norms.1.le, by norm_num, gluingLoss (by norm_num [abs_div])⟩
instance : ModeData 4 5.3536013411889699167003161 0.20 0.00000000001 :=
  ⟨.U,rfl,by norm_num [Radial.eigen, Radial.Family.idx,Radial.lU,Radial.scaleL],
   Cub.norms.2.1.le, by norm_num, gluingLoss (by norm_num [abs_div])⟩
instance : ModeData 2 8.2495548152006576577748647 0.83 0.00000000001 :=
  ⟨.E,rfl,by norm_num [Radial.eigen, Radial.Family.idx,Radial.lE,Radial.scaleL],
   Cub.norms.2.2.1.le, by norm_num, gluingLoss (by norm_num [abs_div])⟩

/-- The spectral coefficients of the glued family depend linearly on
its d parameters. The two series are the squared norm and squared
residual by Parseval, on the zero-mean subspace. The bounds in the
last two fields require the geometric identifications. For the lower
bound N denotes the glued norm divided by the Euclidean parameter norm.
The triangle inequality bounds its decrease by the area factor times
the pointwise gluing error.
For the upper bound one takes a point maximizing the vector residual,
uses scalarity of the residual Gram matrix and area 4π, and applies the
cutoff product rule there. The local polynomial estimate, quintic
derivative bounds and quotient costs are evaluated in Lean. -/
structure Modes (lam : ℕ → ℝ) (d : ℕ) (c n D G : ℝ) [data : ModeData d c n D] where
  coeff : (Fin d → ℝ) →ₗ[ℝ] ℕ → ℝ
  scale : (Fin d → ℝ) → ℝ
  mass : (Fin d → ℝ) → ℝ
  residual : (Fin d → ℝ) → ℝ
  positive : ∀ x, x ≠ 0 → 0 < scale x
  parseval : ∀ x, HasSum (fun i => (coeff x i)^2) (mass x)
  defect : ∀ x, HasSum (fun i => (lam i - c)^2 * (coeff x i)^2) (residual x)
  glued : ∀ x, x ≠ 0 → ∃ N : ℝ, mass x = N^2 * scale x ∧
    data.tile.componentNorm - Real.sqrt (4*Real.pi)*|D| ≤ N
  chart : ∀ x, x ≠ 0 → ∃ u : Radial.Chart,
    (d:ℝ) * residual x ≤ 4*Real.pi*(u.estimate data.tile D G)^2 * scale x

theorem Modes.lower {lam : ℕ → ℝ} {d : ℕ} {c n D G : ℝ} [data : ModeData d c n D]
    (m : Modes lam d c n D G) (x : Fin d → ℝ) (ne : x ≠ 0) :
    (n-0.000000001)^2 * m.scale x ≤ m.mass x := by
  obtain ⟨N,eq,h⟩ := m.glued x ne
  have a : n-0.000000001 ≤ N := (sub_le_sub data.component data.gluing).trans h
  rw [eq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr data.tolerance) a 2) (m.positive x ne).le

theorem Modes.upper {lam : ℕ → ℝ} {d : ℕ} {c n D G : ℝ} [data : ModeData d c n D]
    (m : Modes lam d c n D G) (x : Fin d → ℝ) (ne : x ≠ 0) :
    (d:ℝ) * m.residual x ≤ 4*3.1416*(glueError D G)^2 * m.scale x := by
  obtain ⟨u,h⟩ := m.chart x ne
  exact h.trans (mul_le_mul_of_nonneg_right (u.estimate_sq data.tile D G) (m.positive x ne).le)

def Budget (lam : ℕ → ℝ) := ∀ s : Finset ℕ, 1 + ∑ i ∈ s, heat (lam i) < 2.621

theorem windowFinite {lam : ℕ → ℝ} (b : Budget lam) {c r : ℝ}
    (u : c + r ≤ 8.24956) : Set.Finite {i | |lam i - c| ≤ r} := by
  by_contra bad
  obtain ⟨s,sub,card⟩ := Set.Infinite.exists_subset_card_eq bad 32
  have e := band s lam heatRates.2.2.1 (by
    intro i hi
    have h : |lam i - c| ≤ r := sub hi
    linarith only [u,(abs_le.mp h).2])
  rw [card] at e
  norm_num at e
  linarith only [e,b s]

theorem Modes.window {lam : ℕ → ℝ} {d : ℕ} {c n D G r : ℝ} [ModeData d c n D]
    (m : Modes lam d c n D G) (b : Budget lam) (u : c+r ≤ 8.24956) (pr : 0 ≤ r)
    (accuracy : 4*3.1416*(glueError D G)^2 < (d:ℝ) * (r^2 * (n-0.000000001)^2)) :
    ∃ t : Finset ℕ, t.card = d ∧ ∀ i ∈ t, |lam i - c| ≤ r := by
  classical
  let s := (windowFinite b u).toFinset
  have member (i : ℕ) : i ∈ s ↔ |lam i-c| ≤ r := Set.Finite.mem_toFinset _
  let A : (Fin d → ℝ) →ₗ[ℝ] ↥s → ℝ :=
    { toFun := fun x i => m.coeff x i.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    by_contra ne
    have lower : r^2 * m.mass x ≤ m.residual x := by
      apply hasSum_le _ ((m.parseval x).mul_left (r^2)) (m.defect x)
      intro i
      by_cases h : i ∈ s
      · have z : m.coeff x i = 0 := congrFun e (⟨i,h⟩ : ↥s)
        simp [z]
      · have l : r ≤ |lam i-c| := (lt_of_not_ge (mt (member i).mpr h)).le
        have a : r^2 ≤ (lam i-c)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ pr l 2
        exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
    have hi := (m.upper x ne).trans_lt (mul_lt_mul_of_pos_right accuracy (m.positive x ne))
    have lo := (mul_le_mul_of_nonneg_left (m.lower x ne) (sq_nonneg r)).trans lower
    linarith only [hi,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) d)]
  have count := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi,Fintype.card_fin, Fintype.card_coe] at count
  obtain ⟨t,sub,size⟩ := Finset.exists_subset_card_eq count
  exact ⟨t,size,fun i hi => (member i).mp (sub hi)⟩

/-- Raw quasimode inputs. No spectral multiplicities or interval
projections are postulated. -/
structure Quasimodes (gap : ℝ) where
  lam : ℕ → ℝ
  first : lam 0 = gap
  budget : Budget lam
  T : Modes lam 3 center 0.39 0.000000000004 0.00000000021
  rho : Modes lam 4 5.3536013411889699167003161 0.20 0.00000000001 0.0000000006
  E : Modes lam 2 8.2495548152006576577748647 0.83 0.00000000001 0.0000000006

theorem Quasimodes.enclosure {gap : ℝ} (q : Quasimodes gap) :
    center - 5/10000000 ≤ gap := by
  obtain ⟨a,ca,ma⟩ := q.T.window (r:=0.0000005) q.budget
    (by norm_num [center]) (by norm_num) (by norm_num [glueError,abs_div])
  obtain ⟨b,cb,mb⟩ := q.rho.window (r:=0.000003) q.budget
    (by norm_num) (by norm_num) (by norm_num [glueError,abs_div])
  obtain ⟨c,cc,mc⟩ := q.E.window (r:=0.000003) q.budget
    (by norm_num) (by norm_num) (by norm_num [glueError,abs_div])
  have ab : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro i ia ib
    have u := (abs_le.mp (ma i ia)).2
    unfold center at u
    linarith only [u,(abs_le.mp (mb i ib)).1]
  have abc : Disjoint (a ∪ b) c := by
    apply Finset.disjoint_left.mpr
    intro i iab ic
    have l := (abs_le.mp (mc i ic)).1
    rcases Finset.mem_union.mp iab with ia|ib
    · have u := (abs_le.mp (ma i ia)).2
      unfold center at u
      linarith only [u,l]
    · linarith only [l,(abs_le.mp (mb i ib)).2]
  exact HeatData.enclosure ⟨q.lam,q.first,q.budget,a,b,c,ab,abc,⟨ca,cb,cc⟩,ma,mb,mc⟩
#print axioms Modes.window
#print axioms Quasimodes.enclosure
end
end Bolza
