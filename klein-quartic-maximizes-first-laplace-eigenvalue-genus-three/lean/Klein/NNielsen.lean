import NHandle
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.Prod

/-! # Two theorems of Nielsen on the free group of rank two
Free groups of finite rank are Hopfian, so two generators of the free group of rank two form a
basis. An automorphism that acts trivially on the abelianization is inner: a generating pair is
shortened by elementary moves and conjugations until it consists of the two letters, and the
moves have a normal form that the exponent matrix determines. -/
open Function
set_option Elab.async false

namespace Klein.Hopf
variable {α : Type} [DecidableEq α]

/-- An injective partial map of a finite set extends to a permutation. -/
theorem extend {n : ℕ} (A : Set (Fin n)) (f : Fin n → Fin n) (h : Set.InjOn f A) : ∃ e : Equiv.Perm (Fin n), ∀ x ∈ A, e x = f x := by
  classical
  let g : A ≃ f '' A := Equiv.Set.imageOfInjOn f A h
  let e := g.extendSubtype
  exact ⟨e,fun x hx => by
    have := g.extendSubtype_apply_of_mem x hx
    exact this⟩

/-- Finitely generated: the kernel of an onto endomorphism dies in every finite group. -/
theorem kernel_dies {F : Type} [Group F] {Q : Type} [Group Q] [Finite (F →* Q)] (f : F →* F) (s : Surjective f)
    {x : F} (h : f x = 1) (q : F →* Q) : q x = 1 := by
  have inj : Injective fun q : F →* Q => q.comp f := fun a b e => by
    ext y; obtain ⟨z,rfl⟩ := s y; exact DFunLike.congr_fun e z
  obtain ⟨r,rfl⟩ := (Finite.injective_iff_surjective.mp inj) q
  simp [h]

theorem step_ne {L : List (α × Bool)} (r : FreeGroup.reduce L = L) (i : ℕ) (h : i+1 < L.length) :
    ¬(L[i].1 = L[i+1].1 ∧ L[i].2 = !L[i+1].2) := by
  rintro ⟨a,b⟩
  have s : L = L.take i ++ (L[i].1,L[i].2) :: (L[i].1,!L[i].2) :: L.drop (i+2) := by
    have e2 : (L[i].1,!L[i].2) = L[i+1] := by ext <;> simp [a,b]
    rw [e2]
    conv_lhs => rw [←List.take_append_drop i L,List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons h]
  exact FreeGroup.reduce.not (r.trans s)

theorem residual [Finite α] {x : FreeGroup α} (hx : x ≠ 1) : ∃ (n : ℕ) (q : FreeGroup α →* Equiv.Perm (Fin n)), q x ≠ 1 := by
  classical
  set L := x.toWord with hL
  have red : FreeGroup.reduce L = L := FreeGroup.reduce_toWord x
  set n := L.length with hn
  have pos : 0 < n := by
    rw [hn,List.length_pos_iff]; exact fun e => hx (FreeGroup.toWord_eq_nil_iff.mp e)
  -- the letter at i sends i+1 to i
  let up (a : α) : Set (Fin (n+1)) := {k | (∃ h : k.val < n, L[k.val] = (a,false)) ∨ ∃ h : 0 < k.val, L[k.val-1]'(by omega) = (a,true)}
  let g (a : α) (k : Fin (n+1)) : Fin (n+1) := if h : ∃ h : k.val < n, L[k.val] = (a,false) then ⟨k.val+1,by have := h.1; omega⟩ else ⟨k.val-1,by omega⟩
  have clash (a : α) (k : ℕ) (h : k < n) (p : 0 < k) (u : L[k] = (a,false)) (v : L[k-1]'(by omega) = (a,true)) : False := by
    obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    refine step_ne red m h ?_
    simp only [Nat.add_sub_cancel] at v
    rw [u,v]; simp
  have clash' (a : α) (k : ℕ) (h : k+1 < n) (u : L[k] = (a,false)) (v : L[k+1] = (a,true)) : False := by
    refine step_ne red k h ?_
    rw [u,v]; simp
  have inj (a : α) : Set.InjOn (g a) (up a) := by
    intro j hj k hk e
    by_cases p : ∃ h : j.val < n, L[j.val] = (a,false) <;> by_cases q : ∃ h : k.val < n, L[k.val] = (a,false)
    · simp only [g,dif_pos p,dif_pos q,Fin.mk.injEq] at e; exact Fin.ext (by omega)
    · simp only [g,dif_pos p,dif_neg q,Fin.mk.injEq] at e
      obtain ⟨hk0,hk1⟩ := hk.resolve_left q
      obtain ⟨hj0,hj1⟩ := p
      have e' : k.val-1 = j.val+1 := by omega
      simp only [e'] at hk1
      exact (clash' a _ (by omega) hj1 hk1).elim
    · simp only [g,dif_neg p,dif_pos q,Fin.mk.injEq] at e
      obtain ⟨hj0,hj1⟩ := hj.resolve_left p
      obtain ⟨hk0,hk1⟩ := q
      have e' : j.val-1 = k.val+1 := by omega
      simp only [e'] at hj1
      exact (clash' a _ (by omega) hk1 hj1).elim
    · simp only [g,dif_neg p,dif_neg q,Fin.mk.injEq] at e
      obtain ⟨hj0,_⟩ := hj.resolve_left p
      obtain ⟨hk0,_⟩ := hk.resolve_left q
      exact Fin.ext (by omega)
  choose e he using fun a => extend (up a) (g a) (inj a)
  refine ⟨n+1,FreeGroup.lift e,fun z => ?_⟩
  have act (i : ℕ) (h : i < n) : (cond L[i].2 (e L[i].1) (e L[i].1)⁻¹) ⟨i+1,by omega⟩ = ⟨i,by omega⟩ := by
    rcases b : L[i].2 with _|_
    · have u : L[i] = (L[i].1,false) := by ext <;> simp [b]
      have m : (⟨i,by omega⟩ : Fin (n+1)) ∈ up L[i].1 := Or.inl ⟨h,u⟩
      rw [cond_false,Equiv.Perm.inv_eq_iff_eq,he _ _ m]
      simp only [g]; rw [dif_pos ⟨h,u⟩]
    · have u : L[i] = (L[i].1,true) := by ext <;> simp [b]
      have m : (⟨i+1,by omega⟩ : Fin (n+1)) ∈ up L[i].1 := Or.inr ⟨by simp,by simpa using u⟩
      rw [cond_true,he _ _ m]
      simp only [g]; rw [dif_neg]
      · simp
      · rintro ⟨h',w⟩
        exact clash _ (i+1) h' (by omega) w (by simpa using u)
  have run : ∀ k ≤ n, ((L.drop (n-k)).map fun p => cond p.2 (e p.1) (e p.1)⁻¹).prod ⟨n,by omega⟩ = ⟨n-k,by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [hn]
    | succ k ih =>
      intro h
      have c : n-(k+1) < L.length := by omega
      have t : n-(k+1)+1 = n-k := by omega
      rw [List.drop_eq_getElem_cons c,List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
      simp only [t]
      rw [ih (by omega)]
      have := act (n-(k+1)) (by omega)
      simp only [t] at this
      exact this
  have w := run n le_rfl
  have v : FreeGroup.lift e x = (L.map fun p => cond p.2 (e p.1) (e p.1)⁻¹).prod := by
    conv_lhs => rw [←FreeGroup.mk_toWord (x:=x),FreeGroup.lift.mk]
  simp only [Nat.sub_self,List.drop_zero] at w
  rw [←v,z] at w
  have := congrArg Fin.val w
  simp at this; omega

/-- A free group of finite rank is Hopfian (Malcev). -/
theorem hopf [Finite α] (f : FreeGroup α →* FreeGroup α) (s : Surjective f) : Injective f := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra n
  obtain ⟨n,q,h⟩ := residual n
  haveI : Finite (FreeGroup α →* Equiv.Perm (Fin n)) := Finite.of_equiv _ (FreeGroup.lift (α:=α) (β:=Equiv.Perm (Fin n)))
  exact h (kernel_dies f s hx q)
end Klein.Hopf

namespace Klein.Inner
abbrev F := FreeGroup Bool
abbrev a : F := FreeGroup.of false
abbrev b : F := FreeGroup.of true
def E (x y : F) : F →* F := FreeGroup.lift fun c => cond c y x
@[simp] theorem E_a (x y : F) : E x y a = x := by simp [E,a]
@[simp] theorem E_b (x y : F) : E x y b = y := by simp [E,b]
theorem ext' {f g : F →* F} (h : f a = g a) (k : f b = g b) : f = g := by
  ext c; cases c; exacts [h,k]
theorem eta (f : F →* F) : E (f a) (f b) = f := ext' (by simp) (by simp)

def Sim (f g : F →* F) : Prop := ∃ t, ∀ z, g z = t*f z*t⁻¹
theorem Sim.refl (f : F →* F) : Sim f f := ⟨1,fun z => by simp⟩
theorem Sim.symm {f g} (h : Sim f g) : Sim g f := by obtain ⟨t,h⟩ := h; exact ⟨t⁻¹,fun z => by rw [h]; group⟩
theorem Sim.trans {f g k} (h : Sim f g) (i : Sim g k) : Sim f k := by
  obtain ⟨t,h⟩ := h; obtain ⟨u,i⟩ := i; exact ⟨u*t,fun z => by rw [i,h]; group⟩
theorem Sim.right {f g} (h : Sim f g) (k : F →* F) : Sim (f.comp k) (g.comp k) := by
  obtain ⟨t,h⟩ := h; exact ⟨t,fun z => h _⟩
theorem Sim.left {f g} (h : Sim f g) (k : F →* F) : Sim (k.comp f) (k.comp g) := by
  obtain ⟨t,h⟩ := h; exact ⟨k t,fun z => by simp [h]⟩
theorem sim_of {f g : F →* F} (t : F) (h : g a = t*f a*t⁻¹) (k : g b = t*f b*t⁻¹) : Sim f g := by
  have : g = (MulAut.conj t).toMonoidHom.comp f := ext' (by simpa using h) (by simpa using k)
  exact ⟨t,fun z => by rw [this]; simp⟩

abbrev Sg := Bool × Bool × Bool
def pw (s : Bool) (z : F) : F := cond s z z⁻¹
def D (d : Sg) : F →* F := E (pw d.2.1 (cond d.1 b a)) (pw d.2.2 (cond d.1 a b))
/-- `G false`: b ↦ ab. `G true`: a ↦ ab. The second flag selects the inverse. -/
def G : Bool → Bool → F →* F
  | false,true => E a (a*b)
  | false,false => E a (a⁻¹*b)
  | true,true => E (a*b) b
  | true,false => E (a*b⁻¹) b
theorem G_inv (c s : Bool) : (G c s).comp (G c !s) = MonoidHom.id _ := by
  cases c <;> cases s <;> refine ext' ?_ ?_ <;> simp [G]
def ts : List F := [1,a,a⁻¹,b,b⁻¹,a*b,b⁻¹*a⁻¹,b*a,a⁻¹*b⁻¹,a*b⁻¹,b*a⁻¹,a⁻¹*b,b⁻¹*a]
theorem D_mul : ∀ d e : Sg, ∃ k : Sg, (D d).comp (D e) = D k := by
  have h : ∀ d e : Sg, ∃ k : Sg, D d (D e a) = D k a ∧ D d (D e b) = D k b := by decide +kernel
  intro d e; obtain ⟨k,p,q⟩ := h d e; exact ⟨k,ext' p q⟩
theorem D_G (d : Sg) (c s : Bool) : ∃ c' s', Sim ((D d).comp (G c s)) ((G c' s').comp (D d)) := by
  have h : ∀ (d : Sg) (c s : Bool), ∃ c' s', ∃ t ∈ ts, (G c' s') (D d a) = t*(D d (G c s a))*t⁻¹ ∧ (G c' s') (D d b) = t*(D d (G c s b))*t⁻¹ := by decide +kernel
  obtain ⟨c',s',t,_,p,q⟩ := h d c s
  exact ⟨c',s',sim_of t p q⟩
/-- An inverse move is a move between signed permutations. -/
theorem G_neg (c : Bool) : ∃ d e : Sg, Sim (G c false) ((D d).comp ((G c true).comp (D e))) := by
  have h : ∀ c : Bool, ∃ d e : Sg, ∃ t ∈ ts, D d (G c true (D e a)) = t*(G c false a)*t⁻¹ ∧ D d (G c true (D e b)) = t*(G c false b)*t⁻¹ := by decide +kernel
  obtain ⟨d,e,t,_,p,q⟩ := h c
  exact ⟨d,e,sim_of t p q⟩
theorem G_turn (c : Bool) : ∃ e : Sg, Sim ((G c true).comp (G (!c) false)) ((G (!c) true).comp (D e)) := by
  have h : ∀ c : Bool, ∃ e : Sg, ∃ t ∈ ts, G (!c) true (D e a) = t*(G c true (G (!c) false a))*t⁻¹ ∧ G (!c) true (D e b) = t*(G c true (G (!c) false b))*t⁻¹ := by decide +kernel
  obtain ⟨e,t,_,p,q⟩ := h c
  exact ⟨e,sim_of t p q⟩

def W : List Bool → F →* F
  | [] => MonoidHom.id _
  | c::w => (W w).comp (G c true)
def Canon (f : F →* F) : Prop := ∃ d w e, Sim f ((D d).comp ((W w).comp (D e)))
theorem Canon.sim {f g} (h : Canon f) (s : Sim g f) : Canon g := by
  obtain ⟨d,w,e,k⟩ := h; exact ⟨d,w,e,s.trans k⟩
theorem Canon.sign {f} (h : Canon f) (k : Sg) : Canon (f.comp (D k)) := by
  obtain ⟨d,w,e,h⟩ := h
  obtain ⟨m,hm⟩ := D_mul e k
  exact ⟨d,w,m,by rw [←hm]; exact h.right (D k)⟩
theorem canon_word (d : Sg) (w : List Bool) (c s : Bool) : Canon ((D d).comp ((W w).comp (G c s))) := by
  have one : D (false,true,true) = MonoidHom.id _ := ext' (by simp [D,pw]) (by simp [D,pw])
  cases s with
  | true => exact ⟨d,c::w,(false,true,true),by rw [one]; exact Sim.refl _⟩
  | false =>
    cases w with
    | nil =>
      obtain ⟨p,q,h⟩ := G_neg c
      obtain ⟨m,hm⟩ := D_mul d p
      refine ⟨m,[c],q,?_⟩
      rw [←hm]
      exact h.left (D d)
    | cons k w =>
      by_cases e : k = c
      · subst e
        refine ⟨d,w,(false,true,true),?_⟩
        have : (W (k::w)).comp (G k false) = W w := by
          change ((W w).comp (G k true)).comp (G k false) = _
          rw [MonoidHom.comp_assoc]; exact (congrArg (W w).comp (G_inv k true)).trans (MonoidHom.comp_id _)
        rw [this,one]; exact Sim.refl _
      · obtain rfl : c = !k := by cases c <;> cases k <;> simp_all
        obtain ⟨m,h⟩ := G_turn k
        exact ⟨d,(!k)::w,m,(h.left (W w)).left (D d)⟩
theorem Canon.move {f} (h : Canon f) (c s : Bool) : Canon (f.comp (G c s)) := by
  obtain ⟨d,w,e,h⟩ := h
  obtain ⟨c',s',k⟩ := D_G e c s
  refine ((canon_word d w c' s').sign e).sim ((h.right (G c s)).trans ?_)
  exact (k.left (W w)).left (D d)
theorem Canon.unmove {f} (c s : Bool) (h : Canon (f.comp (G c s))) : Canon f := by
  have := h.move c (!s)
  rwa [MonoidHom.comp_assoc,G_inv,MonoidHom.comp_id] at this

/-! exponents -/
def expo : F →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (if b then (0,1) else (1,0))
def p (z : F) : ℤ := (expo z).toAdd.1
def q (z : F) : ℤ := (expo z).toAdd.2
@[simp] theorem p_mul (x y : F) : p (x*y) = p x+p y := by simp [p]
@[simp] theorem q_mul (x y : F) : q (x*y) = q x+q y := by simp [q]
@[simp] theorem p_inv (x : F) : p x⁻¹ = -p x := by simp [p]
@[simp] theorem q_inv (x : F) : q x⁻¹ = -q x := by simp [q]
@[simp] theorem p_a : p a = 1 := by simp [p,expo,a]
@[simp] theorem q_a : q a = 0 := by simp [q,expo,a]
@[simp] theorem p_b : p b = 0 := by simp [p,expo,b]
@[simp] theorem q_b : q b = 1 := by simp [q,expo,b]
def size (f : F →* F) : ℤ := |p (f a)|+|q (f a)|+(|p (f b)|+|q (f b)|)
theorem size_right (f : F →* F) (d : Sg) : size (f.comp (D d)) = size f := by
  obtain ⟨s,u,v⟩ := d
  cases s <;> cases u <;> cases v <;> simp [size,D,pw] <;> ring
theorem D_abs (d : Sg) (z : F) : |p (D d z)|+|q (D d z)| = |p z|+|q z| := by
  have h : ∃ s u : ℤ, (s = 1 ∨ s = -1) ∧ (u = 1 ∨ u = -1) ∧ ((∀ z, p (D d z) = s*p z ∧ q (D d z) = u*q z) ∨ ∀ z, p (D d z) = s*q z ∧ q (D d z) = u*p z) := by
    let sg (t : Bool) : ℤ := cond t 1 (-1)
    have hs (t : Bool) : sg t = 1 ∨ sg t = -1 := by cases t <;> simp [sg]
    obtain ⟨s,u,v⟩ := d
    cases s
    · refine ⟨sg u,sg v,hs u,hs v,.inl fun z => ?_⟩
      induction z using FreeGroup.induction_on with
      | C1 => simp [p,q]
      | Cp x => rw [show (pure x : F) = FreeGroup.of x from rfl]; cases x <;> cases u <;> cases v <;> simp [D,pw,sg,E,p,q,expo]
      | Ci x h => rw [show (pure x : F) = FreeGroup.of x from rfl] at *; simp only [map_inv,p_inv,q_inv,h.1,h.2]; constructor <;> ring
      | Cm x y h k => simp only [map_mul,p_mul,q_mul,h.1,h.2,k.1,k.2]; constructor <;> ring
    · refine ⟨sg v,sg u,hs v,hs u,.inr fun z => ?_⟩
      induction z using FreeGroup.induction_on with
      | C1 => simp [p,q]
      | Cp x => rw [show (pure x : F) = FreeGroup.of x from rfl]; cases x <;> cases u <;> cases v <;> simp [D,pw,sg,E,p,q,expo]
      | Ci x h => rw [show (pure x : F) = FreeGroup.of x from rfl] at *; simp only [map_inv,p_inv,q_inv,h.1,h.2]; constructor <;> ring
      | Cm x y h k => simp only [map_mul,p_mul,q_mul,h.1,h.2,k.1,k.2]; constructor <;> ring
  obtain ⟨s,u,hs,hu,h|h⟩ := h
  all_goals rw [(h z).1,(h z).2]; rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> simp [add_comm]
theorem size_left (f : F →* F) (d : Sg) : size ((D d).comp f) = size f := by
  simp only [size,MonoidHom.comp_apply,D_abs]
theorem size_word (w : List Bool) : 0 ≤ p (W w a) ∧ 0 ≤ q (W w a) ∧ 0 ≤ p (W w b) ∧ 0 ≤ q (W w b) ∧ 1 ≤ p (W w a)+q (W w a) ∧ 1 ≤ p (W w b)+q (W w b) ∧
    2+w.length ≤ p (W w a)+q (W w a)+p (W w b)+q (W w b) := by
  induction w with
  | nil => simp [W]
  | cons c w h =>
    cases c <;> simp only [W,G,MonoidHom.comp_apply,E_a,E_b,map_mul,p_mul,q_mul,List.length_cons] <;> push_cast <;> omega
theorem expo_sim {f g : F →* F} (h : Sim f g) (z : F) : expo (g z) = expo (f z) := by
  obtain ⟨t,h⟩ := h; rw [h,map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul]
theorem canon_id {f : F →* F} (h : Canon f) (k : ∀ z, expo (f z) = expo z) : Sim f (MonoidHom.id _) := by
  obtain ⟨d,w,e,h⟩ := h
  have s : size ((D d).comp ((W w).comp (D e))) = 2 := by
    have r (z : F) := (expo_sim h z).trans (k z)
    simp only [size,p,q,r]; exact (show |p a|+|q a|+(|p b|+|q b|) = 2 by simp)
  rw [size_left,size_right] at s
  obtain ⟨h1,h2,h3,h4,_,_,h7⟩ := size_word w
  rw [size,abs_of_nonneg h1,abs_of_nonneg h2,abs_of_nonneg h3,abs_of_nonneg h4] at s
  obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨m,hm⟩ := D_mul d e
  have h' : Sim f (D m) := by rw [←hm]; exact h
  have r (z : F) := (expo_sim h' z).trans (k z)
  have : D m = MonoidHom.id _ := by
    have ra := r a; have rb := r b
    have pa : p (D m a) = 1 := by rw [p,ra]; exact p_a
    have qb : q (D m b) = 1 := by rw [q,rb]; exact q_b
    obtain ⟨s,u,v⟩ := m
    cases s <;> cases u <;> cases v <;> simp [D,pw] at pa qb
    exact ext' (by simp [D,pw]) (by simp [D,pw])
  rwa [this] at h'
end Klein.Inner

namespace Klein.Length
variable {α : Type} [DecidableEq α]
abbrev len (x : FreeGroup α) : ℕ := x.norm
/-- length of the common prefix -/
def lcp : List (α × Bool) → List (α × Bool) → ℕ
  | u::l, v::m => if u = v then lcp l m+1 else 0
  | _, _ => 0
theorem lcp_le (l m : List (α × Bool)) : lcp l m ≤ l.length ∧ lcp l m ≤ m.length := by
  induction l generalizing m with
  | nil => simp [lcp]
  | cons u l h => cases m with
    | nil => simp [lcp]
    | cons v m =>
      have := h m
      simp only [lcp]; split
      · simp only [List.length_cons]; omega
      · simp
theorem lcp_comm (l m : List (α × Bool)) : lcp l m = lcp m l := by
  induction l generalizing m with
  | nil => cases m <;> simp [lcp]
  | cons u l h => cases m with
    | nil => simp [lcp]
    | cons v m => simp only [lcp,h m,eq_comm]
theorem lcp_min (l m n : List (α × Bool)) : min (lcp l m) (lcp m n) ≤ lcp l n := by
  induction l generalizing m n with
  | nil => simp [lcp]
  | cons u l h => cases m with
    | nil => simp [lcp]
    | cons v m => cases n with
      | nil => simp [lcp]
      | cons w n =>
        have := h m n
        simp only [lcp]
        split_ifs <;> simp_all
theorem lcp_get (l m : List (α × Bool)) (i : ℕ) (h : i < lcp l m) : l[i]? = m[i]? := by
  induction l generalizing m i with
  | nil => simp [lcp] at h
  | cons u l k => cases m with
    | nil => simp [lcp] at h
    | cons v m =>
      simp only [lcp] at h
      split at h
      · subst_vars; cases i with
        | zero => rfl
        | succ i => simpa using k m i (by omega)
      · omega
def Red' (l : List (α × Bool)) : Prop := l.Chain' fun u v => ¬(u.1 = v.1 ∧ u.2 = !v.2)
theorem red_iff (l : List (α × Bool)) : FreeGroup.reduce l = l ↔ Red' l := by
  constructor
  · intro r
    rw [Red',List.chain'_iff_get]
    intro i h
    rintro ⟨x,y⟩
    simp only [List.get_eq_getElem] at x y
    have h' : i+1 < l.length := by omega
    have s : l = l.take i ++ (l[i].1,l[i].2) :: (l[i].1,!l[i].2) :: l.drop (i+2) := by
      have e2 : (l[i].1,!l[i].2) = l[i+1] := by ext <;> simp [x,y]
      rw [e2]
      conv_lhs => rw [←List.take_append_drop i l,List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons h']
    exact FreeGroup.reduce.not (r.trans s)
  · intro h
    induction l with
    | nil => rfl
    | cons u l k =>
      rw [FreeGroup.reduce.cons,k h.tail]
      cases l with
      | nil => rfl
      | cons v l =>
        have := (List.chain'_cons.mp h).1
        simp only; rw [if_neg this]
theorem word_red (x : FreeGroup α) : Red' x.toWord := (red_iff _).mp (FreeGroup.reduce_toWord x)
theorem len_mk {l : List (α × Bool)} (h : Red' l) : len (FreeGroup.mk l) = l.length := by
  rw [len,FreeGroup.norm,FreeGroup.toWord_mk,(red_iff l).mpr h]
theorem inv_red {l : List (α × Bool)} (h : Red' l) : Red' (FreeGroup.invRev l) := by
  rw [←red_iff,FreeGroup.reduce_invRev,(red_iff l).mpr h]
/-- The length of a quotient. -/
theorem len_list (l m : List (α × Bool)) (hl : Red' l) (hm : Red' m) : len ((FreeGroup.mk l)⁻¹*FreeGroup.mk m)+2*lcp l m = l.length+m.length := by
  induction l generalizing m with
  | nil => simp [lcp,←FreeGroup.one_eq_mk,len_mk hm]
  | cons u l h => cases m with
    | nil => rw [←FreeGroup.one_eq_mk,mul_one,len,FreeGroup.norm_inv_eq]; simpa [lcp] using len_mk hl
    | cons v m =>
      simp only [lcp]
      split
      · rename_i e; subst e
        have := h m hl.tail hm.tail
        have c : (FreeGroup.mk (u::l))⁻¹*FreeGroup.mk (u::m) = (FreeGroup.mk l)⁻¹*FreeGroup.mk m := by
          have s (k : List (α × Bool)) : FreeGroup.mk (u::k) = FreeGroup.mk [u]*FreeGroup.mk k := by rw [FreeGroup.mul_mk]; rfl
          rw [s l,s m]; group
        rw [c]; simp only [List.length_cons]; omega
      · rename_i e
        rw [FreeGroup.inv_mk,FreeGroup.mul_mk,len_mk]
        · simp [FreeGroup.invRev_length]
        · refine (inv_red hl).append hm ?_
          intro x hx y hy
          simp only [FreeGroup.invRev,List.map_cons,List.reverse_cons,List.getLast?_append,List.getLast?_singleton,List.head?_cons,Option.mem_def,Option.some_or,Option.some.injEq] at hx hy
          subst hx; subst hy
          rintro ⟨p,q⟩
          exact e (Prod.ext p (by simpa using q))
def c (x y : FreeGroup α) : ℕ := lcp x.toWord y.toWord
theorem c_len (x y : FreeGroup α) : len (x⁻¹*y)+2*c x y = len x+len y := by
  have := len_list x.toWord y.toWord (word_red x) (word_red y)
  rwa [FreeGroup.mk_toWord,FreeGroup.mk_toWord] at this
theorem c_comm (x y : FreeGroup α) : c x y = c y x := lcp_comm _ _
theorem c_min (x y z : FreeGroup α) : min (c x y) (c y z) ≤ c x z := lcp_min _ _ _
theorem c_le (x y : FreeGroup α) : c x y ≤ len x ∧ c x y ≤ len y := lcp_le _ _
/-- No element overlaps its inverse in one half. -/
theorem c_self {x : FreeGroup α} (h : x ≠ 1) : 2*c x⁻¹ x < len x := by
  by_contra bad
  set l := x.toWord with hl
  have r : Red' l := word_red x
  have n0 : 0 < l.length := by rw [List.length_pos_iff]; exact fun e => h (FreeGroup.toWord_eq_nil_iff.mp e)
  have b' : l.length ≤ 2*lcp (FreeGroup.invRev l) l := by
    have : c x⁻¹ x = lcp (FreeGroup.invRev l) l := by rw [c,FreeGroup.toWord_inv]
    rw [←this]; exact not_lt.mp bad
  have get (i : ℕ) (hi : i < l.length) (k : i < lcp (FreeGroup.invRev l) l) : (l[l.length-1-i].1,!l[l.length-1-i].2) = l[i] := by
    have := lcp_get _ _ i k
    rw [List.getElem?_eq_getElem (by simpa [FreeGroup.invRev_length] using hi),List.getElem?_eq_getElem hi,Option.some.injEq] at this
    rw [←this]; simp [FreeGroup.invRev]
  rcases Nat.even_or_odd' l.length with ⟨m,e|e⟩
  · have g := get (m-1) (by omega) (by omega)
    have i1 : l.length-1-(m-1) = m-1+1 := by omega
    simp only [i1] at g
    have := (List.chain'_iff_get.mp r) (m-1) (by omega)
    simp only [List.get_eq_getElem] at this
    exact this ⟨by rw [←g],by rw [←g]⟩
  · have g := get m (by omega) (by omega)
    have i1 : l.length-1-m = m := by omega
    simp only [i1] at g
    have := congrArg Prod.snd g
    simp at this
theorem prefix_exists (x : FreeGroup α) (n : ℕ) (h : n ≤ len x) : ∃ r : FreeGroup α, len r = n ∧ c x r = n := by
  have rt : Red' (x.toWord.take n) := (word_red x).take n
  have h' : n ≤ x.toWord.length := h
  refine ⟨FreeGroup.mk (x.toWord.take n),?_,?_⟩
  · rw [len_mk rt,List.length_take]; omega
  · rw [c,FreeGroup.toWord_mk,(red_iff _).mpr rt]
    generalize x.toWord = l at h'
    clear h rt
    induction l generalizing n with
    | nil => simp at h' ⊢; subst h'; simp [lcp]
    | cons u l k => cases n with
      | zero => simp [lcp]
      | succ n => simp only [List.take_succ_cons,lcp,if_true]; rw [k n (by simpa using h')]
/-- Conjugation by a common prefix of an element and its inverse. -/
theorem conj_len {g r : FreeGroup α} (h : c g r = len r) (k : c g⁻¹ r = len r) (s : 2*len r ≤ len g) : len (r⁻¹*g*r)+2*len r ≤ len g := by
  have i1 := c_len r g
  rw [c_comm,h] at i1
  have i2 := c_len (g⁻¹*r) r
  have e2 : (g⁻¹*r)⁻¹*r = r⁻¹*g*r := by group
  have n2 : len (g⁻¹*r) = len (r⁻¹*g) := by rw [len,←FreeGroup.norm_inv_eq]; congr 1; group
  rw [e2] at i2
  have i3 := c_len g⁻¹ (g⁻¹*r)
  have e3 : g⁻¹⁻¹*(g⁻¹*r) = r := by group
  have n3 : len g⁻¹ = len g := FreeGroup.norm_inv_eq
  rw [e3] at i3
  have m := c_min (g⁻¹*r) g⁻¹ r
  rw [c_comm (g⁻¹*r) g⁻¹] at m
  omega

/-! reduction of a generating pair -/
section Pair
variable (x y : FreeGroup Bool)
def Letter (u : FreeGroup Bool) : Prop := u = x ∨ u = x⁻¹ ∨ u = y ∨ u = y⁻¹
def val (l : Bool × Bool) : FreeGroup Bool := cond l.2 (cond l.1 y x) (cond l.1 y x)⁻¹

/-- A pair whose length no move reduces, also after a conjugation. -/
structure Tight : Prop where
  x1 : x ≠ 1
  y1 : y ≠ 1
  right : ∀ (s : Bool) t, len x+len y ≤ len (t⁻¹*(x*cond s y y⁻¹)*t)+len (t⁻¹*y*t)
  left : ∀ (s : Bool) t, len x+len y ≤ len (t⁻¹*x*t)+len (t⁻¹*(cond s x x⁻¹*y)*t)

variable {x y}
theorem linv (u : FreeGroup Bool) : len u⁻¹ = len u := FreeGroup.norm_inv_eq
theorem lpos {u : FreeGroup Bool} (h : u ≠ 1) : 1 ≤ len u := Nat.one_le_iff_ne_zero.mpr fun e => h (FreeGroup.norm_eq_zero.mp e)

/-- If an element is covered by its neighbours from both sides, a move and a conjugation shorten the pair. -/
theorem covered {u v : FreeGroup Bool} (h : 2*c u⁻¹ v = len v) (k : 2*c v⁻¹ u = len v) (hv : v ≠ 1) (long : len v ≤ len u) :
    ∃ t, len (t⁻¹*(u*v)*t)+len (t⁻¹*v*t) < len u+len v := by
  have vp := lpos hv
  obtain ⟨r,r1,r2⟩ := prefix_exists v⁻¹ (c v⁻¹ u) (c_le _ _).1
  refine ⟨r,?_⟩
  have g0 := c_len u⁻¹ v
  rw [inv_inv,linv] at g0
  have g1 : len (u*v) = len u := by omega
  have a1 := c_len (u*v)⁻¹ v⁻¹
  have e1 : (u*v)⁻¹⁻¹*v⁻¹ = u := by group
  rw [e1,linv,linv] at a1
  have a2 := c_len (u*v) u
  have e2 : (u*v)⁻¹*u = v⁻¹ := by group
  rw [e2,linv] at a2
  have m1 := c_min (u*v)⁻¹ v⁻¹ r
  have m2 := c_min (u*v) u v⁻¹
  rw [c_comm u v⁻¹] at m2
  have m3 := c_min (u*v) v⁻¹ r
  have b1 := (c_le (u*v)⁻¹ r).2
  have b2 := (c_le (u*v) r).2
  have q := conj_len (g:=u*v) (r:=r) (by omega) (by omega) (by omega)
  have p1 := c_len v⁻¹ r
  rw [inv_inv,linv] at p1
  have p2 := FreeGroup.norm_mul_le r⁻¹ (v*r)
  rw [FreeGroup.norm_inv_eq] at p2
  have e3 : r⁻¹*(v*r) = r⁻¹*v*r := by group
  rw [e3] at p2
  simp only [len] at *
  omega

theorem flip (t z : FreeGroup Bool) : len (t⁻¹*z⁻¹*t) = len (t⁻¹*z*t) := by rw [←linv (t⁻¹*z*t)]; congr 1; group

variable (T : Tight x y)
include T

/-- No product of different letters is shorter, up to conjugation. -/
theorem Tight.all (i j : Bool × Bool) (ne : i.1 ≠ j.1) (t : FreeGroup Bool) :
    len x+len y ≤ len (t⁻¹*(val x y i*val x y j)*t)+len (t⁻¹*val x y j*t) := by
  have r1 := T.right true t; have r2 := T.right false t
  have r3 := T.right true (y⁻¹*t); have r4 := T.right false (y*t)
  have l1 := T.left true t; have l2 := T.left false t
  have l3 := T.left true (x*t); have l4 := T.left false (x⁻¹*t)
  simp only [cond_true,cond_false] at r1 r2 r3 r4 l1 l2 l3 l4
  have e1 : (y⁻¹*t)⁻¹*(x*y)*(y⁻¹*t) = t⁻¹*(y*x)*t := by group
  have e2 : (y⁻¹*t)⁻¹*y*(y⁻¹*t) = t⁻¹*y*t := by group
  have e3 : (y*t)⁻¹*(x*y⁻¹)*(y*t) = t⁻¹*(y⁻¹*x)*t := by group
  have e4 : (y*t)⁻¹*y*(y*t) = t⁻¹*y*t := by group
  have e5 : (x*t)⁻¹*(x*y)*(x*t) = t⁻¹*(y*x)*t := by group
  have e6 : (x*t)⁻¹*x*(x*t) = t⁻¹*x*t := by group
  have e7 : (x⁻¹*t)⁻¹*(x⁻¹*y)*(x⁻¹*t) = t⁻¹*(y*x⁻¹)*t := by group
  have e8 : (x⁻¹*t)⁻¹*x*(x⁻¹*t) = t⁻¹*x*t := by group
  rw [e1,e2] at r3; rw [e3,e4] at r4; rw [e5,e6] at l3; rw [e7,e8] at l4
  have f1 := flip t x; have f2 := flip t y
  have g1 := flip t (x*y); have g2 := flip t (x*y⁻¹); have g3 := flip t (y⁻¹*x); have g4 := flip t (y*x)
  have g5 := flip t (x⁻¹*y); have g6 := flip t (y*x⁻¹)
  simp only [mul_inv_rev,inv_inv] at g1 g2 g3 g4 g5 g6
  obtain ⟨p,q⟩ := i; obtain ⟨p',q'⟩ := j
  cases p <;> cases q <;> cases p' <;> cases q' <;> simp only [val,cond_true,cond_false,ne_eq,not_true_eq_false] at ne ⊢ <;> omega

theorem Tight.ge (i j : Bool × Bool) (ne : i.1 ≠ j.1) : len (val x y i) ≤ len (val x y i*val x y j) ∧ len (val x y j) ≤ len (val x y i*val x y j) := by
  have h := T.all i j ne 1
  have h' := T.all (j.1,!j.2) (i.1,!i.2) (Ne.symm ne) 1
  have iv (k : Bool × Bool) : val x y (k.1,!k.2) = (val x y k)⁻¹ := by obtain ⟨p,q⟩ := k; cases q <;> simp [val]
  have s : len (val x y i)+len (val x y j) = len x+len y := by
    obtain ⟨p,q⟩ := i; obtain ⟨p',q'⟩ := j
    cases p <;> cases q <;> cases p' <;> cases q' <;> simp only [val,cond_true,cond_false,ne_eq,not_true_eq_false,linv] at ne ⊢ <;> omega
  rw [iv,iv,←mul_inv_rev] at h'
  simp only [inv_one,one_mul,mul_one,linv] at h h'
  omega

theorem Tight.ne1 (j : Bool × Bool) : val x y j ≠ 1 := by
  obtain ⟨p,q⟩ := j; cases p <;> cases q <;> simp [val,T.x1,T.y1]

theorem Tight.half (i j : Bool × Bool) (ne : ¬(i.1 = j.1 ∧ i.2 = !j.2)) :
    2*c (val x y i)⁻¹ (val x y j) ≤ len (val x y i) ∧ 2*c (val x y i)⁻¹ (val x y j) ≤ len (val x y j) ∧
      (i.1 = j.1 → 2*c (val x y i)⁻¹ (val x y j) < len (val x y j)) := by
  by_cases e : i.1 = j.1
  · obtain rfl : i = j := Prod.ext e (by revert ne; rw [e]; cases i.2 <;> cases j.2 <;> simp)
    have := c_self (T.ne1 i)
    exact ⟨this.le,this.le,fun _ => this⟩
  · have := T.ge i j e
    have l := c_len (val x y i)⁻¹ (val x y j)
    rw [inv_inv,linv] at l
    exact ⟨by omega,by omega,fun h => absurd h e⟩

/-- Two neighbours do not cover a letter. -/
theorem Tight.gap (i j k : Bool × Bool) (n1 : ¬(i.1 = j.1 ∧ i.2 = !j.2)) (n2 : ¬(j.1 = k.1 ∧ j.2 = !k.2)) :
    c (val x y i)⁻¹ (val x y j)+c (val x y j)⁻¹ (val x y k) < len (val x y j) := by
  have h := T.half i j n1; have h' := T.half j k n2
  by_contra bad
  have o1 : i.1 ≠ j.1 := fun e => by have := h.2.2 e; omega
  have o2 : j.1 ≠ k.1 := fun e => by
    have := h'.2.2 e
    have : len (val x y j) = len (val x y k) := by
      obtain ⟨p,q⟩ := j; obtain ⟨p',q'⟩ := k; simp only at e; subst e
      cases p <;> cases q <;> cases q' <;> simp [val]
    omega
  have full1 : 2*c (val x y i)⁻¹ (val x y j) = len (val x y j) := by omega
  have full2 : 2*c (val x y j)⁻¹ (val x y k) = len (val x y j) := by omega
  have nj := T.ne1 j
  have hv := c_self nj
  have ik : i.1 = k.1 := by revert o1 o2; cases i.1 <;> cases j.1 <;> cases k.1 <;> simp
  by_cases e : i.2 = k.2
  · obtain rfl : i = k := Prod.ext ik e
    obtain ⟨t,ht⟩ := covered full1 full2 nj (by omega)
    have := T.all i j o1 t
    have s : len (val x y i)+len (val x y j) = len x+len y := by
      clear * - o1
      obtain ⟨p,q⟩ := i; obtain ⟨p',q'⟩ := j
      cases p <;> cases q <;> cases p' <;> cases q' <;> simp only [val,cond_true,cond_false,ne_eq,not_true_eq_false,linv] at o1 ⊢ <;> omega
    omega
  · have ek : val x y k = (val x y i)⁻¹ := by
      clear * - ik e
      obtain ⟨p,q⟩ := i; obtain ⟨p',q'⟩ := k; simp only at ik e; subst ik
      cases p <;> cases q <;> cases q' <;> simp [val] at e ⊢
    rw [ek] at full2
    have m := c_min (val x y j)⁻¹ (val x y i)⁻¹ (val x y j)
    omega

/-- In the product of a reduced word some part of every letter is left. -/
theorem Tight.word (l : List (Bool × Bool)) : ∀ z, Red' (l++[z]) → ∀ k : Bool × Bool, ¬(z.1 = k.1 ∧ z.2 = !k.2) →
    c (val x y z)⁻¹ (val x y k) < c (((l++[z]).map (val x y)).prod)⁻¹ (val x y z)⁻¹ ∧
      l.length+1+c (val x y z)⁻¹ (val x y k) ≤ len ((l++[z]).map (val x y)).prod := by
  induction l using List.reverseRecOn with
  | nil =>
    intro z _ k hk
    have h := T.half z k hk
    have p := lpos (T.ne1 z)
    have e := c_len (val x y z)⁻¹ (val x y z)⁻¹
    rw [inv_mul_cancel,len,FreeGroup.norm_one] at e
    have e' := linv (val x y z)
    simp only [List.nil_append,List.map_cons,List.map_nil,List.prod_singleton,List.length_nil]
    simp only [len] at *
    omega
  | append_singleton l i ih =>
    intro z r k hk
    have r' : Red' (l++[i]) := List.Chain'.left_of_append r
    have a : ¬(i.1 = z.1 ∧ i.2 = !z.2) := by
      have := (List.chain'_append.mp r).2.2 i (by simp) z (by simp)
      exact this
    obtain ⟨h1,h2⟩ := ih i r' z a
    have g := T.gap i z k a hk
    set P := ((l++[i]).map (val x y)).prod with hP
    have pe : ((l++[i]++[z]).map (val x y)).prod = P*val x y z := by rw [List.map_append,List.prod_append,←hP]; simp
    rw [pe]
    have m1 := c_min P⁻¹ (val x y i)⁻¹ (val x y z)
    have m2 := c_min (val x y i)⁻¹ P⁻¹ (val x y z)
    rw [c_comm (val x y i)⁻¹ P⁻¹] at m2
    have c1 := c_len P⁻¹ (val x y z)
    rw [inv_inv,linv] at c1
    have c2 := c_len (P*val x y z)⁻¹ (val x y z)⁻¹
    have e : (P*val x y z)⁻¹⁻¹*(val x y z)⁻¹ = P := by group
    rw [e,linv,linv] at c2
    simp only [List.length_append,List.length_singleton]
    omega
end Pair
end Klein.Length

/-! ### The two theorems -/
namespace Klein.Inner
open Klein.Length

theorem E_word (x y w : F) : E x y w = (w.toWord.map (val x y)).prod := by
  conv_lhs => rw [←FreeGroup.mk_toWord (x:=w),E,FreeGroup.lift.mk]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  obtain ⟨p,q⟩ := l; cases p <;> cases q <;> rfl

theorem inv_turn {u v : F} (h : u = v⁻¹) : v = u⁻¹ := by rw [h,inv_inv]

/-- A tight generating pair consists of the two letters, up to order and sign. -/
theorem tight_canon {x y : F} (T : Tight x y) (s : Surjective (E x y)) : Canon (E x y) := by
  have one (u : F) (hu : len u = 1) : ∃ k, u = val x y k := by
    obtain ⟨w,hw⟩ := s u
    rw [E_word] at hw
    have r := word_red w
    rcases e : w.toWord.reverse with _|⟨z,l⟩
    · rw [List.reverse_eq_nil_iff] at e
      rw [e] at hw
      rw [←hw] at hu; simp at hu
    · have e' : w.toWord = l.reverse++[z] := by rw [←List.reverse_reverse w.toWord,e]; simp
      rw [e'] at hw r
      have := (T.word l.reverse z r z (by simp)).2
      rw [hw,hu] at this
      have n : l.reverse = [] := List.length_eq_zero_iff.mp (by omega)
      rw [n] at hw
      exact ⟨z,by simpa using hw.symm⟩
  obtain ⟨i,hi⟩ := one a (FreeGroup.norm_of _)
  obtain ⟨j,hj⟩ := one b (FreeGroup.norm_of _)
  have id0 : D (false,true,true) = MonoidHom.id _ := ext' (by simp [D,pw]) (by simp [D,pw])
  have ab : p a = 1 ∧ q a = 0 ∧ p b = 0 ∧ q b = 1 := by simp
  have done (d : Sg) (hx : x = D d a) (hy : y = D d b) : Canon (E x y) := by
    refine ⟨d,[],(false,true,true),?_⟩
    rw [id0]
    have : E x y = (D d).comp ((W []).comp (MonoidHom.id _)) := ext' (by simpa [W] using hx) (by simpa [W] using hy)
    rw [←this]; exact Sim.refl _
  rw [hi,hj] at ab
  obtain ⟨i1,i2⟩ := i; obtain ⟨j1,j2⟩ := j
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;> simp only [val,cond_true,cond_false,p_inv,q_inv] at ab hi hj <;> first
    | (exfalso; omega)
    | (refine done (false,true,true) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (false,true,false) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (false,false,true) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (false,false,false) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (true,true,true) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (true,true,false) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (true,false,true) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)
    | (refine done (true,false,false) ?_ ?_ <;> simp only [D,E_a,E_b,pw,cond_true,cond_false] <;> first | exact hi.symm | exact hj.symm | exact inv_turn hi | exact inv_turn hj)

theorem cyclic_not {f : F →* F} (s : Surjective f) (z : F) (h : ∀ w, f w ∈ Subgroup.zpowers z) : False := by
  obtain ⟨u,hu⟩ := s a; obtain ⟨v,hv⟩ := s b
  obtain ⟨m,hm⟩ := h u; obtain ⟨n,hn⟩ := h v
  rw [hu] at hm; rw [hv] at hn
  have pz (k : ℤ) : p (z^k) = k*p z ∧ q (z^k) = k*q z := by simp [p,q]
  have h1 := pz m; have h2 := pz n
  simp only at hm hn
  rw [hm,p_a,q_a] at h1; rw [hn,p_b,q_b] at h2
  have : (1:ℤ) = 0 := by linear_combination h1.1*1+(m*p z)*h2.2-(n*p z)*h1.2-0*h2.1
  exact one_ne_zero this

theorem Sim.surjective {f g : F →* F} (h : Sim f g) (s : Surjective f) : Surjective g := fun z => by
  obtain ⟨t,h⟩ := h; obtain ⟨w,hw⟩ := s (t⁻¹*z*t); exact ⟨w,by rw [h,hw]; group⟩

/-- Every generating pair has a normal form (Nielsen). -/
theorem canon_all : ∀ (n : ℕ) (x y : F), len x+len y ≤ n → Surjective (E x y) → Canon (E x y) := by
  intro n
  induction n with
  | zero =>
    intro x y h s
    have hx : x = 1 := FreeGroup.norm_eq_zero.mp (by simp only [len] at h; omega)
    have hy : y = 1 := FreeGroup.norm_eq_zero.mp (by simp only [len] at h; omega)
    subst hx; subst hy
    refine (cyclic_not s 1 fun w => ?_).elim
    have : E 1 1 = 1 := ext' (by simp) (by simp)
    rw [this]; exact one_mem _
  | succ n ih =>
    intro x y h s
    have step (c s' : Bool) (t : F) (u v : F) (hu : E x y (G c s' a) = u) (hv : E x y (G c s' b) = v)
        (l : len (t⁻¹*u*t)+len (t⁻¹*v*t) < len x+len y) : Canon (E x y) := by
      have m : Sim ((E x y).comp (G c s')) (E (t⁻¹*u*t) (t⁻¹*v*t)) :=
        sim_of t⁻¹ (by rw [E_a,←hu,inv_inv]; rfl) (by rw [E_b,←hv,inv_inv]; rfl)
      have o : Surjective ((E x y).comp (G c s')) := by
        refine s.comp fun z => ⟨G c (!s') z,?_⟩
        exact DFunLike.congr_fun (G_inv c s') z
      exact ((ih _ _ (by omega) (m.surjective o)).sim m).unmove c s'
    by_contra bad
    refine bad (tight_canon ⟨?_,?_,fun s' t => ?_,fun s' t => ?_⟩ s)
    · rintro rfl
      refine cyclic_not s y fun w => ?_
      have : (E 1 y).range ≤ Subgroup.zpowers y := by
        refine FreeGroup.lift.range_le ?_; rintro _ ⟨c,rfl⟩; cases c; exacts [one_mem _,Subgroup.mem_zpowers y]
      exact this ⟨w,rfl⟩
    · rintro rfl
      refine cyclic_not s x fun w => ?_
      have : (E x 1).range ≤ Subgroup.zpowers x := by
        refine FreeGroup.lift.range_le ?_; rintro _ ⟨c,rfl⟩; cases c; exacts [Subgroup.mem_zpowers x,one_mem _]
      exact this ⟨w,rfl⟩
    · by_contra k
      exact bad (step true s' t (x*cond s' y y⁻¹) y (by cases s' <;> simp [G]) (by cases s' <;> simp [G]) (not_le.mp k))
    · by_contra k
      exact bad (step false s' t x (cond s' x x⁻¹*y) (by cases s' <;> simp [G]) (by cases s' <;> simp [G]) (not_le.mp k))

end Klein.Inner

namespace Klein.Fuchs
open Primitive.Lifted Spline.Deck.Patches.Window.Handle

theorem generate_surjective {x y : F2} (h : generate x y) : Surjective (Inner.E x y) :=
  fun z => h (fun z => ∃ w, Inner.E x y w = z) ⟨1,map_one _⟩ (by rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨u*v,map_mul _ _ _⟩)
    (by rintro _ ⟨u,rfl⟩; exact ⟨u⁻¹,map_inv _ _⟩) ⟨_,Inner.E_a x y⟩ ⟨_,Inner.E_b x y⟩ z

/-- Two elements that generate the free group of rank two form a basis. -/
theorem nielsen_pairs : NielsenPairs := fun x y h =>
  have s := generate_surjective h
  ⟨MulEquiv.ofBijective (Inner.E x y) ⟨Hopf.hopf _ s,s⟩,Inner.E_a x y,Inner.E_b x y⟩

/-- An automorphism of the free group of rank two that is trivial on the abelianization is inner. -/
theorem nielsen_inner : NielsenInner := fun f h => by
  have e : Inner.E (f Inner.a) (f Inner.b) = f.toMonoidHom := Inner.eta f.toMonoidHom
  have s : Surjective (Inner.E (f Inner.a) (f Inner.b)) := by rw [e]; exact f.surjective
  have c := Inner.canon_all _ _ _ le_rfl s
  rw [e] at c
  obtain ⟨t,k⟩ := Inner.canon_id c h
  refine ⟨t⁻¹,fun x => ?_⟩
  have := k x
  simp only [MonoidHom.id_apply] at this
  conv_lhs => rw [this]
  change t⁻¹*(t*f x*t⁻¹) = f x*t⁻¹
  group

#print axioms nielsen_pairs
#print axioms nielsen_inner
end Klein.Fuchs
