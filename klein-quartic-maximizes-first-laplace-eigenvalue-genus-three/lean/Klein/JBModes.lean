import JBChannels
import JBEnumerate
/-! Reflection of the finite Fourier modes, the exceptional
coordinate at infinity, and the doubled central frequency. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000


def sideIndex (n : ℕ) (b : Bool) := if b then 68-n else 68+n

theorem indexCalc : ∀ n : Fin 69, ∀ k : Fin 7, ∀ b : Bool,
    n.val * (if b then 7-k.val else k.val) % 7 =
    (ind (sideIndex n.val b) * k.val) % 7 := by decide +kernel

theorem rootReduce (i : ℕ) : ζ ^ (i%7) = ζ^i := by
  calc
    _ = ζ ^ (i%7+7*(i/7)) := by rw [pow_add,pow_mul,order7,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem finite_mode (n : ℕ) (hn : n ≤ 68) (b : Bool) :
    mode b (firstMode n) = rowV (sideIndex n b) := by
  ext k
  change Trial.vector b k.val (firstMode n) =
    if k.val=7 then 0 else (ζ ^ ind (sideIndex n b))^k.val
  simp only [Trial.vector,(location ⟨n,by omega⟩).1]
  by_cases h : k.val=7
  · simp [h]
  have v : (k.val == 7) = false := beq_eq_false_iff_ne.mpr h
  simp only [v,beq_self_eq_true,if_true,Bool.false_eq_true,if_false,h]
  have u : n * (if b then 7-k.val else k.val) % 7 =
      ind (sideIndex n b) * k.val % 7 := indexCalc ⟨n,by omega⟩ ⟨k.val,by omega⟩ b
  rw [u,← pow_mul]
  exact rootReduce _

theorem infinity_mode (n : ℕ) (hn : n ≤ 68) (d : n%7 = 0) (b : Bool) :
    mode b (firstMode n+1) = infV := by
  ext k
  change Trial.vector b k.val (firstMode n+1) = if k.val=7 then 1 else 0
  simp only [Trial.vector,(location ⟨n,by omega⟩).2 d]
  by_cases h : k.val=7 <;> simp [h]

def A (b : Bool) (i : ℕ) := exactAmplitude i • mode b i
def joined (b : Bool) (n : ℕ) :=
  A b (firstMode n) + if n%7=0 then A b (firstMode n+1) else 0

theorem centeredAmp (i : ℕ) (h : mdeg i = 0) (b : Bool) :
    number i b = (2:ℂ) * exactAmplitude (if b then 1 else 0) := by
  cases b <;> apply Complex.ext <;> simp [number,atom,h,firstMode,exactAmplitude] <;> ring

theorem paired_zero :
    joined false 0 + joined true 0 = fourier.V 68 := by
  have q (b : Bool) : joined b 0 = exactAmplitude 0 • rowV 68 + exactAmplitude 1 • infV := by
    rw [joined,if_pos rfl,A,A,finite_mode _ (by decide),infinity_mode _ (by decide) rfl]
    cases b <;> rfl
  rw [q,q,Channels.V,centeredAmp 68 (by decide),centeredAmp 68 (by decide)]
  change _ = (2 * exactAmplitude 0) • rowV 68 + (2 * exactAmplitude 1) • infV
  module

theorem paired_pos (n : ℕ) (hp : 1 ≤ n) (hn : n ≤ 68) (b : Bool) :
    joined b n = fourier.V (sideIndex n b) := by
  have q : mdeg (sideIndex n b) = n := by unfold sideIndex mdeg freqZ; split <;> omega
  have p : number (sideIndex n b) false = exactAmplitude (firstMode n) := by
    apply Complex.ext <;> simp [number,atom,q,show n≠0 by omega,exactAmplitude]
  rw [joined,A,finite_mode n hn,Channels.V,p]
  by_cases d : n%7 = 0
  · have u : number (sideIndex n b) true = exactAmplitude (firstMode n+1) := by
      apply Complex.ext <;> simp [number,atom,q,show n≠0 by omega,exactAmplitude,d]
    rw [u,if_pos d,A,infinity_mode n hn d]
    rfl
  · have u : number (sideIndex n b) true = 0 := by
      apply Complex.ext <;> simp [number,atom,q,d]
    rw [u,if_neg d,zero_smul]
    rfl
#print axioms paired_zero
#print axioms paired_pos
end
end Klein.Stability.Tiles
