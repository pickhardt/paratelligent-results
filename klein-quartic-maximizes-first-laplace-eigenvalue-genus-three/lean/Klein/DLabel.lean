import DNet
import DMatch
import DRim

/-! Signed cuff coordinates, always read at the origin of an edge. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def terminal (i : Fin 6) (e : Bool) : Port := if e then origin i else target i

theorem terminal_edge (i : Fin 6) (e : Bool) :
    edgeAt (terminal i e).1 (terminal i e).2 = i := by
  cases e
  · exact (ports i).2
  · exact (ports i).1

theorem terminal_inj (i : Fin 6) (e d : Bool)
    (h : (terminal i e).1 = (terminal i d).1) : e = d := by
  have t : ∀ j : Fin 6, ∀ b c, (terminal j b).1 = (terminal j c).1 → b = c := by decide
  exact t i e d h

def tick (p : Marking) (i : Fin 6) (e : Bool) (r : ℝ) :=
  if e then r else shift p i - r

def Located (p : Marking) (i : Fin 6) (r : ℝ) (x : Raw) : Prop :=
  ∃ e b s, s ∈ Icc 0 (width p i) ∧ x = bank (terminal i e) b (width p i) s ∧
    ∃ n : ℤ, signed b s = tick p i e r + n * (2 * width p i)

variable {p : Marking} {i j : Fin 6} {r s t : ℝ} {b c e d : Bool} {x y : Raw}
theorem bank_unique
    (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p j))
    (h : bank (terminal i e) b (width p i) s = bank (terminal j d) c (width p j) t) :
    i = j ∧ e = d ∧ b = c ∧ s = t := by
  obtain ⟨hv,hq⟩ := Prod.mk.inj h
  obtain ⟨hb,hw⟩ := Prod.mk.inj hq
  have hj := rim_unique hw
  have hi : i = j := by
    rw [← terminal_edge i e,← terminal_edge j d,hv,hj]
  subst j
  have hd := terminal_inj i e d hv
  subst d
  refine ⟨rfl,rfl,hb,?_⟩
  have hr := rim_cost (s := s) (t := t) p (terminal i e).1 (terminal i e).2
  rw [terminal_edge] at hr
  have u := hr hs ht
  rw [hw,cost_diag] at u
  exact sub_eq_zero.mp (abs_eq_zero.mp u.symm)

theorem locate_bank (ht : t ∈ Icc 0 (width p j)) :
    Located p i r (bank (terminal j d) c (width p j) t) ↔
    i = j ∧ ∃ n : ℤ, signed c t = tick p i d r + n * (2 * width p i) := by
  constructor
  · rintro ⟨e,b,s,hs,h,q⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := bank_unique hs ht h.symm
    exact ⟨rfl,q⟩
  · rintro ⟨rfl,h⟩
    exact ⟨d,c,t,ht,rfl,h⟩

theorem locate_stitch (h : matchAt (width p j) (shift p j) b c s t) :
    Located p i r (bank (origin j) b (width p j) s) ↔
    Located p i r (bank (target j) c (width p j) t) := by
  rw [show origin j = terminal j true from rfl,show target j = terminal j false from rfl,
    locate_bank h.1,locate_bank h.2.1]
  obtain ⟨_,_,m,hm⟩ := h
  simp only [tick,if_true,Bool.false_eq_true,if_false]
  constructor <;> rintro ⟨rfl,n,hn⟩ <;> refine ⟨rfl,m-n,?_⟩ <;>
    rw [Int.cast_sub] <;> linarith only [hm,hn]

theorem locate_seam {v : Fin 4} {k : Fin 3}
    (h : Located p i r (v,b,seamPoint k t)) : Located p i r (v,!b,seamPoint k t) := by
  obtain ⟨e,c,s,hs,h,n,hn⟩ := h
  obtain ⟨hv,hq⟩ := Prod.mk.inj h
  obtain ⟨hb,hw⟩ := Prod.mk.inj hq
  subst c
  refine ⟨e,!b,s,hs,Prod.ext hv (Prod.ext rfl hw),?_⟩
  rcases rim_end (width_pos p i) hs hw.symm with eq|eq
  · subst s
    exact ⟨n,by simpa [signed] using hn⟩
  · subst s
    cases b
    · refine ⟨n+1,?_⟩
      simp only [signed,Bool.false_eq_true,if_false,Bool.not_false,if_true,
        Int.cast_add,Int.cast_one] at hn ⊢
      linarith only [hn]
    · refine ⟨n-1,?_⟩
      simp only [signed,Bool.false_eq_true,if_false,Bool.not_true,if_true,
        Int.cast_sub,Int.cast_one] at hn ⊢
      linarith only [hn]

theorem locate_unique (hx : Located p i r x) (hy : Located p i r y)
    (h : sheet x = sheet y) : x = y := by
  obtain ⟨e,b,s,hs,rfl,ms⟩ := hx
  obtain ⟨d,c,t,ht,rfl,mt⟩ := hy
  obtain ⟨hv,hb⟩ := Prod.mk.inj h
  have hd := terminal_inj i e d hv
  subst d
  change b = c at hb
  subst c
  have match_zero {w : ℝ} (hw : w ∈ Icc 0 (width p i))
      (m : ∃ n : ℤ, signed b w = tick p i e r + n * (2 * width p i)) :
      matchAt (width p i) (tick p i e r) b true w 0 := by
    exact ⟨hw,⟨le_rfl,(width_pos p i).le⟩,by simpa only [signed,if_true,add_zero] using m⟩
  have q := match_same (width_pos p i) (match_zero hs ms) (match_zero ht mt)
  rw [sub_self,abs_zero,abs_eq_zero,sub_eq_zero] at q
  rw [q]

#print axioms locate_unique
end
end Klein.Hexagonal
