import SixProof
import Relabel
import Mathlib.Data.List.Perm.Basic
namespace Klein.Six
open Pf Search Seed
set_option maxHeartbeats 2000000

def Law (xs : L) (A : Matrix) := ∀ i ∈ xs, ∀ j ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs,
    cross i j = true → cross c i = true → cross c j = true →
    cross z i = true → cross z j = true → cross c z = false →
    A c i * A c j = A z i * A z j

/-- Conditions prior to any choice of disjoint curves. -/
structure System (g : L) : Prop where
  count : g.length = 19
  unique : g.Nodup
  bounds : ∀ x ∈ g, 0 < x ∧ x < 64
  triangles : ∀ i ∈ g, ∀ j ∈ g, cross i j = true → (i ^^^ j) ∉ g
  diamonds : ∃ A, Signed g A ∧ Law g A

theorem translate {xs : L} {f : Nat → Nat} (hm : Witt.Isometry f)
    {A : Matrix} (a : Signed xs A)
    (d : ∀ i ∈ xs, ∀ j ∈ xs, ∀ c ∈ xs, ∀ z ∈ xs,
      cross i j = true → cross c i = true → cross c j = true →
      cross z i = true → cross z j = true → cross c z = false →
      A c i * A c j = A z i * A z j) :
    ∃ B, Signed (xs.map f) B ∧ Law (xs.map f) B := by
  let B : Matrix := fun i j => A (invert f i) (invert f j)
  have val (i j : Nat) (hi : i ∈ xs) (hj : j ∈ xs) :
      B (f i) (f j) = A i j := by simp [B,cancelIso hm (a.labels i hi),cancelIso hm (a.labels j hj)]
  have b : Signed (xs.map (f)) B := by
    constructor
    · intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      exact hm.bound x (a.labels x hx)
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
      rw [val y x hy hx,val x y hx hy,a.skew x hx y hy]
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
      rw [val x y hx hy,(congruent hm (a.labels x hx) (a.labels y hy)).2]
      exact a.support x hx y hy
  refine ⟨B,b,?_⟩
  intro i hi j hj c hc z hz ij ci cj zi zj cz

  have e : B c i * B c j = B z i * B z j := by
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hi
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hj
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hc
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hz
    have f (x y) (hx : x ∈ xs) (hy : y ∈ xs) := (congruent hm (a.labels x hx) (a.labels y hy)).2
    rw [val _ _ hC hI,val _ _ hC hJ,val _ _ hZ hI,val _ _ hZ hJ]
    apply d I hI J hJ C hC Z hZ <;> first | (rw [← f _ _ (by assumption) (by assumption)]; assumption)
  exact e
theorem rowZero {s : Sign} {i j c d : Nat}
    (e : term s (oriented c i) * term s (oriented c j) =
         term s (oriented d i) * term s (oriented d j)) :
    s.bit (rowD i j c d) = false := by
  rw [← term_mul,← term_mul] at e
  unfold term at e
  unfold rowD
  rw [s.add]
  split at e <;> split at e <;> simp_all

theorem bits {xs : L} {B : Matrix} (b : Signed xs B) (d : Law xs B) :
    Diamonds (encode B) xs := by
  intro i hi j hj c hc z hz ij ci cj zi zj cz
  apply rowZero
  have e := d i hi j hj c hc z hz ij ci cj zi zj cz
  rw [← b.decode hc hi,← b.decode hc hj,← b.decode hz hi,← b.decode hz hj] at e
  simpa [entry,ci,cj,zi,zj] using e

variable {g u v : L} {f : Nat → Nat}

theorem System.map (h : System g) (hf : Witt.Isometry f) : System (g.map f) := by
  obtain ⟨A,a,d⟩ := h.diamonds
  refine ⟨by simp [h.count],h.unique.map_on (fun x hx y hy => hf.inj _ _ (a.labels _ hx) (a.labels _ hy)),
    ?_,?_,translate hf a d⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact ⟨hf.pos x (h.bounds x hx).1 (a.labels _ hx),hf.bound x (a.labels _ hx)⟩
  · intro i hi j hj c t
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    obtain ⟨z,hz,e⟩ := List.mem_map.mp t
    have bx := a.labels _ hx
    have by' := a.labels _ hy
    rw [hf.form _ _ bx by'] at c
    rw [← hf.xor _ _ bx by'] at e
    have ee := hf.inj _ _ (a.labels _ hz) (Nat.xor_lt_two_pow (n:=6) bx by') e
    exact h.triangles _ hx _ hy c (ee ▸ hz)

theorem System.reorder (h : System g) (p : u.Perm g) : System u := by
  obtain ⟨A,a,d⟩ := h.diamonds
  have sub := p.subset
  exact ⟨p.length_eq.trans h.count,p.nodup_iff.mpr h.unique,
    fun x hx => h.bounds _ (sub hx),
    fun i hi j hj e ij => h.triangles _ (sub hi) _ (sub hj) e (sub ij),
    A,⟨fun _ hi => a.labels _ (sub hi),fun _ hi _ hj => a.skew _ (sub hi) _ (sub hj),
    fun _ hi _ hj => a.support _ (sub hi) _ (sub hj)⟩,
    fun _ hi _ hj _ hc _ hz => d _ (sub hi) _ (sub hj) _ (sub hc) _ (sub hz)⟩

theorem System.family {cap : Bool} (h : System g)
    (limit : cap = true → ∀ p, 0 < p → size g p ≤ 2) : ∃ s, Family cap s g := by
  obtain ⟨A,a,d⟩ := h.diamonds
  exact ⟨_,h.count,h.unique,a.labels,h.triangles,limit,bits a d⟩

theorem pullSet {n : Nat} (h : System g) (hf : Witt.Isometry f)
    (sub : u ⊆ g.map f) (p : Has n u) : Has n g := by
  obtain ⟨t,b,d,l,a⟩ := p
  have lift (x) (hx : x ∈ t) : invert f x ∈ g ∧ f (invert f x) = x := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (sub (b hx))
    rw [cancelIso hf (h.bounds _ hy).2]
    exact ⟨hy,rfl⟩
  refine ⟨t.map (invert f),?_,d.map_on ?_,by simp [l],?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (lift _ hx).1
  · intro x hx y hy e
    exact (lift _ hx).2.symm.trans ((congrArg f e).trans (lift _ hy).2)
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    rw [← hf.form _ _ (h.bounds _ (lift _ hx).1).2 (h.bounds _ (lift _ hy).1).2,
        (lift _ hx).2,(lift _ hy).2]
    exact a _ hx _ hy

theorem splitOff (h : System g) (n : u.Nodup) (sub : u ⊆ g) :
    ∃ v : L, (u ++ v).Perm g ∧ System (u ++ v) := by
  obtain ⟨l,e,a⟩ := List.subperm_iff.mp (n.subperm sub)
  obtain ⟨v,p⟩ := a.exists_perm_append
  have perm := p.symm.trans e
  exact ⟨v,perm,h.reorder perm⟩

theorem lowOrth : (List.range 8).all (fun i => (List.range 8).all
    (fun j => !cross i j)) = true := by decide +kernel

theorem extraBound {n : Nat} (hn : u.length = n) (sm : ∀ i ∈ u, i < 8)
    (h : System (u ++ v)) (no : ¬ Has (n+1) (u ++ v)) : bounded v := by
  intro x hx
  refine ⟨?_,(h.bounds x (List.mem_append_right _ hx)).2⟩
  by_contra! e
  obtain ⟨nd,_,dj⟩ := List.nodup_append.mp h.unique
  have small : ∀ i ∈ x::u, i < 8 := by simp [e]; exact sm
  apply no
  refine ⟨x::u,List.cons_subset.mpr ⟨List.mem_append_right _ hx,
    fun _ hi => List.mem_append_left _ hi⟩,List.nodup_cons.mpr ⟨fun hi => dj hi hx,nd⟩,
    by simp [hn],?_⟩
  intro i hi j hj
  have r := List.all_eq_true.mp lowOrth _ (List.mem_range.mpr (small i hi))
  simpa using List.all_eq_true.mp r _ (List.mem_range.mpr (small j hj))

end Klein.Six
