import MClear

/-! # Actual portions of the transverse curves
Work with the times of the geodesic, in either orientation. Prove
injectivity directly from the length floor, even for the portion
straddling the chosen endpoint of the period. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {t p k : ℕ} {e : ℤ}

theorem short_inj (C : Cycles l) (sys : ∀ i, 3.92932 < l i)
    {i : ℕ} (short : l i < 4.19) {r s : ℝ}
    (lt : |s-r| < l i) (eq : C.path i r = C.path i s) : r = s := by
  have impossible (x y : ℝ) (h : x < y) (u : y-x < l i) (hit : C.path i x = C.path i y) :
      False := by
    have A := C.toFamily.displacement i x (y-x) (by linarith) (by rwa [add_sub_cancel])
    have B := C.toFamily.displacement i y (l i - (y-x)) (by linarith)
      (by rw [show y+(l i-(y-x))=x+l i by ring,C.primitive];exact hit.symm)
    have low (d : ℝ) (pos : 0 < d) (w : Displaces l (cosh d)) : 3.92932 < d := by
      obtain ⟨j,b,b₀,v⟩ := w
      have a₀ := (sys j).trans_le (le_mul_of_one_le_left (C.positiveLength j).le
        (show (1:ℝ) ≤ b by exact_mod_cast b₀))
      rw [cosh_le_cosh,abs_of_pos pos,abs_of_pos (show 0 < b*l j by linarith only [a₀])] at v
      exact a₀.trans_le v
    linarith only [short,low _ (by linarith only [h] : 0 < y-x) A,
      low _ (by linarith only [u] : 0 < l i - (y-x)) B]
  rcases lt_trichotomy r s with h|h|h
  · exact (impossible r s h ((le_abs_self _).trans_lt lt) eq).elim
  · exact h
  · rw [abs_sub_comm] at lt
    exact (impossible s r h ((le_abs_self _).trans_lt lt) eq.symm).elim

/-- An oriented embedded interval with exactly the prescribed end cuffs
and no cuff in its open interior. No circuit order is part of this test. -/
structure Portion (C : Cycles l) (rank : ℕ → ℕ) (c : Mark.L) (t : ℕ) (e : ℤ)
    (p k : ℕ) (x y : ℝ) : Prop where
  different : p ≠ k
  extent : 0 < e*(y-x) ∧ e*(y-x) < l (rank t)
  start : ∃ r, C.path (rank t) x = C.path (rank p) r
  finish : ∃ s, C.path (rank t) y = C.path (rank k) s
  inside : ∀ r, e*x < e*r → e*r < e*y → ∀ i ∈ c, ∀ s, C.path (rank t) r ≠ C.path (rank i) s
  embedded : Set.InjOn (C.path (rank t)) (Set.uIcc x y)

theorem portion (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19)
    (ht : t ∈ g) (tc : t ∉ c) (sg : Mark.Sign e)
    (hp : p ∈ itineraryOf c t) (hk : k ∈ itineraryOf c t)
    (b : Before (itineraryOf c t) (clockAt C rank c t e) p k) :
    let time := whenAt C rank c t e
    Portion C rank c t e p k (leftTime (itineraryOf c t) k e (l (rank t)) (time p)) (time k) := by
  intro time
  let w := itineraryOf c t
  let x := leftTime w k e (l (rank t)) (time p)
  let f := clockAt C rank c t e
  have head : f (w.headD 0) = 0 := clock_head _ _ _ _ _
  have box : ∀ i ∈ w, f i ∈ Set.Ico 0 (l (rank t)) :=
    fun _ hi => clock_range n m ht tc sg hi
  have e2 : (e:ℝ) * e = 1 := by rcases sg with rfl|rfl <;> norm_num
  let start := (C.cross (rank t) (rank (w.headD 0))).1
  have fx : e*(x-start) = leftTime w k 1 (l (rank t)) (f p) := by
    change (e:ℝ)*(leftTime w k e (l (rank t)) (time p) - start) =
      leftTime w k 1 (l (rank t)) (e*(time p-start))
    unfold leftTime
    split
    · push_cast
      linear_combination -l (rank t) * e2
    · rfl
  have fy : e*(time k-start) = f k := rfl
  have range : p ≠ k ∧ 0 < e*(time k-x) ∧ e*(time k-x) < l (rank t) := by
    change Before w f p k at b
    unfold Before at b
    unfold leftTime at fx
    obtain ⟨p₀,p₁⟩ := box p hp
    obtain ⟨k₀,k₁⟩ := box k hk
    by_cases h : k = w.headD 0
    · rw [if_pos h] at b fx
      rw [Int.cast_one,one_mul] at fx
      exact ⟨ne_of_apply_ne f b.1.ne',by linarith,by linarith [b.1]⟩
    · rw [if_neg h] at b fx
      exact ⟨ne_of_apply_ne f b.1.ne,by linarith [b.1],by linarith⟩
  refine ⟨range.1,range.2,?_,⟨_,crossing n m ht tc hk e⟩,?_,?_⟩
  · refine ⟨(C.cross (rank t) (rank p)).2,?_⟩
    have E := crossing n m ht tc hp e
    change C.path (rank t) (time p) = _ at E
    rw [leftTime]
    split
    · rw [← zsmul_eq_mul,(C.primitive (rank t)).sub_zsmul_eq]
      exact E
    · exact E
  · intro r lo hi i ci s hit
    have hw := support n m ht tc ci hit
    obtain ⟨z,hz⟩ := time_laps n m ht tc ci hit e
    apply b.clear hp hk head box hw (e*z)
    have g' : f i + ((e*z : ℤ):ℝ)*l (rank t) = e*(r-start) := by
      change (e:ℝ)*(time i-start) + _ = _
      change r = time i + _ at hz
      rw [hz,Int.cast_mul]; ring
    change (e:ℝ)*x < _ at lo
    change _ < (e:ℝ)*time k at hi
    change f i + _ ∈ Set.Ioo (leftTime w k 1 (l (rank t)) (f p)) (f k)
    rw [g']
    constructor <;> linarith only [lo,hi,fx,fy]
  · intro r hr s hs eq
    apply short_inj C sys (short _ (m.early t ht)) _ eq
    change r ∈ Set.uIcc x (time k) at hr
    change s ∈ Set.uIcc x (time k) at hs
    have y := range.2.2
    have z := range.2.1
    rw [Set.mem_uIcc] at hr hs
    rw [abs_lt]
    rcases sg with sg|sg <;> rw [sg] at y z <;> norm_num at y z <;>
      rcases hr with hr|hr <;> rcases hs with hs|hs <;> constructor <;> linarith only [hr,hs,y,z]

#print axioms portion
end Joint
end
end Klein.Pants.Weave.Paving
