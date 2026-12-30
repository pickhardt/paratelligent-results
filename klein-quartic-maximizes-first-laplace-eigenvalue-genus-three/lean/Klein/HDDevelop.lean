import HDRegular
import HDFoot
import HDHolonomy
import GDEndpoint
/-! # From separate annular lifts to the nineteen short names

A cycle is read by its primitive index in the original surface.
After the common twist is absorbed, its three half-turns and its
triangle support determine the original index. Counting indices
keeps coincident lengths distinct. -/
namespace Klein.Pants
open Box Spin Tetra Real Mark
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def orientedTurns (ε : ℕ → ℤ) (n : Pf.Matrix) : Pf.Matrix := fun t i => ε i * n t i

def readIndex (idx : ℕ → (ℕ → ℤ) → ℕ) (i : ℕ) (r : ℕ → ℤ) :=
  idx i (fun j => r (j % count i))

/-- Raw developments in a single initial marking. The sign of a
positive deck generator relative to the twist convention is fixed
for the whole cuff. The same index function is used for the shorter
curves and for arbitrary admissible lifted cycles. -/
structure Development (L₀ : ℝ) (z x : Point) (l : ℕ → ℝ) (g c q : L)
    (rank : ℕ → ℕ) (n : Pf.Matrix) (base : Regular L₀ z) where
  ε : ℕ → ℤ
  signs : ∀ j ∈ c, Mark.Sign (ε j)
  idx : ℕ → (ℕ → ℤ) → ℕ
  placement : (g.map rank).Nodup
  holonomy : ∀ i < 15, ∀ r, Allowed i r →
    1/2 * trace (product x i r) = cosh (l (readIndex idx i r) / 2)
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  quad : ∀ t ∈ q, ∀ i : Fin 15, 12 ≤ i.val → Fits c t i.val →
    readIndex idx i.val (wind c t i.val (orientedTurns ε n) (fun j => 2*base.extra i.val (j%4))) = rank t
  triangle : ∀ t ∈ remaining g c q, ∀ a : Fin 4, Fits c t (3*a.val) →
    ∃ r : ℕ → ℤ, Feet c q a r ∧
      1/2 * trace (product z (3*a.val) r) = cosh (L₀/2) ∧
      readIndex idx (3*a.val) (wind c t (3*a.val) (orientedTurns ε n) r) = rank t

namespace Development
variable {L₀ : ℝ} {z x : Point} {l : ℕ → ℝ} {g c q : L}
    {rank : ℕ → ℕ} {n : Pf.Matrix} {base : Regular L₀ z} (d : Development L₀ z x l g c q rank n base)

theorem read (i : ℕ) (hi : i < 15) (r : ℕ → ℤ) (ok : Allowed i r) :
    raw x i r = cosh (l (readIndex d.idx i r) / 2) :=
  (read_product _ _ _).symm.trans (d.holonomy i hi r ok)

include d in
theorem complete (m : ℕ → ℤ) (i : Fin 15) :
    ∃ j, halfTrace i (adjust x (turns c m)) = cosh (l j / 2) := by
  rw [← standard,apply_turns]
  exact ⟨_,d.read i i.isLt _ (wind_allowed (code_allowed i))⟩

variable (named : Named g c q) (early : ∀ t ∈ g, rank t < 19)
    (m : ℕ → ℤ) (sync : ∀ t ∈ q ++ remaining g c q, ∀ p ∈ Pf.support c t,
      orientedTurns d.ε n t p = m p)

include named early sync in
theorem quadrilateral (i : Fin 15) (hi : 12 ≤ i.val) :
    Early (adjust x (turns c m)) l i := by
  obtain ⟨t,ht,fit⟩ := named.layout.2.2.1 i hi
  have p : code i.val = fun j => 2*base.extra i.val (j%4) := by
    funext j
    simp only [code,if_neg (not_lt.mpr hi),base.zero i.val hi i.isLt (j%4) (by omega),mul_zero]
  have h := d.read i i.isLt (wind c t i.val (orientedTurns d.ε n) (code i.val))
    (wind_allowed (code_allowed i.val))
  rw [multitwist x fit (List.mem_append_left _ ht) sync,standard,p,d.quad t ht i hi fit] at h
  exact ⟨rank t,early _ (named.layout.2.1 _ ht),h⟩

def decode (m : ℕ → ℤ) (i : Fin 12) :=
  let a : Fin 4 := ⟨i.val / 3,by omega⟩
  let k := i.val % 3
  readIndex d.idx (3*a.val) (wind c 0 (3*a.val) (fun _ => m) (key k))

theorem decode_index (a : Fin 4) (k : Fin 3) :
    d.decode m (index a k) = readIndex d.idx (3*a.val) (wind c 0 (3*a.val) (fun _ => m) (key k)) := by
  have e : (index a k).val % 3 = k.val := by simp only [index]; omega
  have h : (⟨(index a k).val / 3, by omega⟩ : Fin 4) = a := by
    apply Fin.ext
    simp only [index]
    omega
  simp only [decode,e,show (index a k).val / 3 = a.val from congrArg Fin.val h]

include named early sync in
theorem lift_triangle (ref : Reference L₀ z) (t : ℕ) (ht : t ∈ remaining g c q) :
    ∃ i : Fin 12, d.decode m i = rank t ∧ Early (adjust x (turns c m)) l (promote i) := by
  obtain ⟨a,fit⟩ := named.layout.2.2.2.1 t ht
  obtain ⟨r,feet,eq,word⟩ := d.triangle t ht a fit
  have ok := feet.allowed named
  rw [read_product] at eq
  obtain ⟨k,keyed⟩ := recover_key ref (by omega : 3*a.val < 12) ok eq
  refine ⟨index a k,?_,rank t,early t (List.mem_filter.mp ht).1,?_⟩
  · rw [d.decode_index m,← word]
    unfold readIndex
    apply congrArg (d.idx (3*a.val))
    funext j
    let i := j % count (3*a.val)
    have b : i < count (3*a.val) := Nat.mod_lt _ (by unfold count; split <;> decide)
    have eqi : i < 3 := by simpa only [count,if_pos (by omega : 3*a.val < 12)] using b
    change wind c 0 (3*a.val) (fun _ => m) (key k.val) i =
      wind c t (3*a.val) (orientedTurns d.ε n) r i
    rw [wind,wind,keyed i eqi,sync t (List.mem_append_right _ ht) _ (fit.hit i b)]
  have h := d.read (3*a.val) (by omega) _ (wind_allowed (c:=c) (t:=t) (n:=orientedTurns d.ε n) ok)
  rw [multitwist x fit (List.mem_append_right _ ht) sync,rekey _ a k keyed,word] at h
  exact h

include named early sync in
theorem ten (ref : Reference L₀ z) :
    ∃ s : Finset (Fin 12), 10 ≤ s.card ∧
      ∀ i ∈ s, Early (adjust x (turns c m)) l (promote i) := by
  classical
  let b := ((remaining g c q).map rank).toFinset
  have nd : ((remaining g c q).map rank).Nodup :=
    named.layout.2.2.2.2.1.map_on (fun _ hi _ hj =>
      List.inj_on_of_nodup_map d.placement (List.mem_filter.mp hi).1 (List.mem_filter.mp hj).1)
  have size : b.card = 10 :=
    (List.toFinset_card_of_nodup nd).trans ((List.length_map rank).trans named.layout.2.2.2.2.2)
  let s := Finset.univ.filter (fun i => Early (adjust x (turns c m)) l (promote i))
  have sub : b ⊆ s.image (d.decode m) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨i,h,e⟩ := d.lift_triangle named early m sync ref t ht
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,h⟩
  exact ⟨s,size.symm.trans_le ((Finset.card_le_card sub).trans Finset.card_image_le),
    fun _ h => (Finset.mem_filter.mp h).2⟩

include d named early in
theorem endpoint (ref : Reference L₀ z) (common : Common g c q n) :
    ∃ m : ℕ → ℤ, Endpoint (adjust x m) l := by
  obtain ⟨v,hv⟩ := common
  let u := fun p => d.ε p * v p
  have h : ∀ t ∈ q ++ remaining g c q, ∀ p ∈ Pf.support c t, orientedTurns d.ε n t p = u p :=
    fun t ht p hp => congrArg (d.ε p * ·) (hv t ht p hp)
  refine ⟨turns c u,?_,d.complete u,d.quadrilateral named early u h,d.ten named early u h ref⟩
  intro k hk
  refine ⟨rank (name c k.val),early _ (named.layout.1 k hk),?_⟩
  rw [adjust,if_pos hk]
  linarith only [d.lengths k hk]

#print axioms endpoint
end Development
end
end Klein.Pants
