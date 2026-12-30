import MBalance
import ADrawRoute

/-! # Choosing coherent cuff directions before developing any words

Only the absolute intersections of four triangles with the six cuffs
are needed. Three triangles give coordinates on the isotropic span of
the cuffs. The fourth forces the sign left undetermined by the first
three. We then orient every non-cuff by one of its intersections. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 35000

namespace BaseTests

/-- Normalize the signs of the first three rows except for the entry
in row two, column two. The fourth row does not hit the first three
cuffs, and hits the fourth exactly once. -/
theorem last_sign (a b c d : Coordinates) (v : Fin 6 → Coordinates)
    (az : form a (v 0) = 1) (ao : form a (v 1) = -1) (at' : form a (v 2) = 0)
    (au : form a (v 3) = 1) (av : form a (v 4) = 0) (aw : form a (v 5) = 0)
    (bz : form b (v 0) = 1) (bo : form b (v 1) = 0) (bt : form b (v 2) = -1)
    (bu : form b (v 3) = 0) (bv : form b (v 4) = 1) (bw : form b (v 5) = 0)
    (cz : form c (v 0) = 0) (co : form c (v 1) = 1)
    (cu : form c (v 3) = 0) (cv : form c (v 4) = 0) (cw : form c (v 5) = 1)
    (dz : form d (v 0) = 0) (do' : form d (v 1) = 0) (dt : form d (v 2) = 0)
    (du : form d (v 3) ≠ 0)
    (p : ∀ i k, form (v i) (v k) = 0) :
    v 0 + v 1 + v 2 = 0 ∧ v 3 + v 4 = v 0 ∧ v 5 = v 1 + v 3 := by
  have inj := detect a b c (v 3) (v 4) (v 5) au av aw bu bv bw cu cv cw
    (p 3 3) (p 3 4) (p 3 5) (p 4 3) (p 4 4) (p 4 5) (p 5 3) (p 5 4) (p 5 5)
  have first : v 3 + v 4 = v 0 := by
    apply inj
    funext i
    fin_cases i <;> simp [tests,p,az,au,av,bz,bu,bv,cz,cu,cv]
  have second : v 5 = v 1 + v 3 := by
    apply inj
    funext i
    fin_cases i <;> simp [tests,p,aw,ao,au,bw,bo,bu,cw,co,cu]
  let z := v 0 + v 1 + v 2
  have za : form a z = 0 := by simp [z,az,ao,at']
  have zb : form b z = 0 := by simp [z,bz,bo,bt]
  have zd : form d z = 0 := by simp [z,dz,do',dt]
  have zc (k) : form z (v k) = 0 := by simp [z,p]
  have decomposition : z = form c z • v 5 := by
    apply inj
    funext i
    simp only [tests,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      map_zsmul,app_z,p,za,zb,zc,aw,bw,cw]
    fin_cases i <;> simp
  have nonzero : form d (v 5) ≠ 0 := by rw [second,map_add,do',zero_add]; exact du
  have coeff : form c z = 0 := by
    have h := congrArg (form d) decomposition
    rw [zd,map_zsmul,zsmul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right nonzero
  exact ⟨decomposition.trans (by rw [coeff,zero_smul]),first,second⟩

theorem normalize (x y : Coordinates) (h : (form x y).natAbs = 1)
    (k : ℤ) (hk : Mark.Sign k) :
    ∃ z : ℤ, Mark.Sign z ∧ form x (z • y) = k := by
  rcases (show form x y = 1 ∨ form x y = -1 by omega) with e|e
  · exact ⟨k,hk,by rw [map_zsmul,e,zsmul_eq_mul,Int.cast_id,mul_one]⟩
  · exact ⟨-k,by unfold Mark.Sign at *; omega,by rw [map_zsmul,e,zsmul_eq_mul,Int.cast_id]; ring⟩

theorem normalizeLeft (x y : Coordinates) (h : (form x y).natAbs = 1) :
    ∃ z : ℤ, Mark.Sign z ∧ form (z • x) y = 1 := by
  obtain ⟨z,hz,e⟩ := normalize x y h 1 (Or.inl rfl)
  exact ⟨z,hz,by rw [map_zsmul,app_z,←map_zsmul]; exact e⟩

theorem orient (f : Fin 7 → Coordinates) (v : Fin 6 → Coordinates)
    (h : ∀ j k, (form (f j) (v k)).natAbs = (Routing.matrix j k).natAbs)
    (d : ∀ i k, form (v i) (v k) = 0) :
    ∃ s : Fin 6 → ℤ, (∀ k, Mark.Sign (s k)) ∧
      let w := fun k => s k • v k
      w 0 + w 1 + w 2 = 0 ∧ w 3 + w 4 = w 0 ∧ w 5 = w 1 + w 3 := by
  have left (i : Fin 7) (k : Fin 6) (z : ℤ) (hz : Mark.Sign z)
      (hi : (Routing.matrix i k).natAbs = 1) :
      (form (z • f i) (v k)).natAbs = 1 := by
    rw [map_zsmul,app_z,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,h i k,hi]
    rcases hz with rfl | rfl <;> decide
  have right (i : Fin 7) (k : Fin 6) (z : ℤ) (hz : Mark.Sign z)
      (hi : (Routing.matrix i k).natAbs = 1) :
      (form (f i) (z • v k)).natAbs = 1 := by
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,h i k,hi]
    rcases hz with rfl | rfl <;> decide
  have miss (i : Fin 7) (k : Fin 6) (z w : ℤ) (hi : (Routing.matrix i k).natAbs = 0) :
      form (z • f i) (w • v k) = 0 := by
    rw [map_zsmul form,app_z,map_zsmul,Int.natAbs_eq_zero.mp ((h i k).trans hi),smul_zero,smul_zero]
  obtain ⟨s0,hs0,h0⟩ := normalize _ _ ((h 0 0).trans (by decide)) 1 (Or.inl rfl)
  obtain ⟨s1,hs1,h1⟩ := normalize _ _ ((h 0 1).trans (by decide)) (-1) (Or.inr rfl)
  obtain ⟨s3,hs3,h3⟩ := normalize _ _ ((h 0 3).trans (by decide)) 1 (Or.inl rfl)
  obtain ⟨b,hb,b0⟩ := normalizeLeft _ _ (right 1 0 s0 hs0 (by decide))
  obtain ⟨s2,hs2,h2⟩ := normalize _ _ (left 1 2 b hb (by decide)) (-1) (Or.inr rfl)
  obtain ⟨s4,hs4,h4⟩ := normalize _ _ (left 1 4 b hb (by decide)) 1 (Or.inl rfl)
  obtain ⟨c,hc,c1⟩ := normalizeLeft _ _ (right 2 1 s1 hs1 (by decide))
  obtain ⟨s5,hs5,h5⟩ := normalize _ _ (left 2 5 c hc (by decide)) 1 (Or.inl rfl)
  let s : Fin 6 → ℤ := ![s0,s1,s2,s3,s4,s5]
  have sg (k) : Mark.Sign (s k) := by fin_cases k <;> simp [s,hs0,hs1,hs2,hs3,hs4,hs5]
  have zero (i : Fin 7) (k : Fin 6) (hi : (Routing.matrix i k).natAbs = 0) :
      form (f i) (s k • v k) = 0 := by simpa only [one_smul] using miss i k 1 (s k) hi
  refine ⟨s,sg,last_sign (f 0) (b • f 1) (c • f 2) (f 3) (fun k => s k • v k)
    h0 h1 (zero 0 2 (by decide)) h3 (zero 0 4 (by decide)) (zero 0 5 (by decide))
    b0 (miss 1 1 b (s 1) (by decide)) h2 (miss 1 3 b (s 3) (by decide)) h4
    (miss 1 5 b (s 5) (by decide)) (miss 2 0 c (s 0) (by decide)) c1
    (miss 2 3 c (s 3) (by decide)) (miss 2 4 c (s 4) (by decide)) h5
    (zero 3 0 (by decide)) (zero 3 1 (by decide)) (zero 3 2 (by decide)) ?_ ?_⟩
  · exact fun e => by have y := right 3 3 (s 3) (sg 3) (by decide); rw [e] at y; contradiction
  · intro i k
    simp only [map_zsmul,app_z,d,smul_zero]

end BaseTests

variable {l : ℕ → ℝ} {a : Surface l} {g c q : Mark.L} {rank : ℕ → ℕ}

/-- Geometric intersection multiplicities determine absolute algebraic
intersection here because every entry is zero or one. -/
theorem table_abs (n : Primitive.Named g c q) (m : Match a g c q rank)
    (t : ℕ) (ht : t ∈ g) (tc : t ∉ c) (p : ℕ) (hp : p ∈ c) :
    (form (a.v (rank t)) (a.v (rank p))).natAbs =
      (flow c (circuitOf c t) p).natAbs := by
  have e := m.meets t ht p ((layoutFacts m.layout).2.2.1 hp)
  have le : a.meet (rank t) (rank p) ≤ 1 := by rw [e]; split <;> decide
  exact (a.absolute le).trans (e.trans ((routeFacts n).2.2 t ht tc p hp).symm)

def CuffBalance (a : Surface l) (c : Mark.L) (rank : ℕ → ℕ) (dir : ℕ → ℤ) : Prop :=
  let v := fun k => dir (name c k) • a.v (rank (name c k))
  v 0 + v 1 + v 2 = 0 ∧ v 3 + v 4 = v 0 ∧ v 5 = v 1 + v 3

theorem choose_cuffs (n : Primitive.Named g c q) (m : Match a g c q rank) :
    ∃ dir : ℕ → ℤ, (∀ p, Mark.Sign (dir p)) ∧ CuffBalance a c rank dir := by
  choose t ht tc hj using (routeFacts n).1
  let f := fun j => a.v (rank (t j))
  let v := fun k : Fin 6 => a.v (rank (name c k))
  have cols := (Routing.columns n).2.1
  have h (j : Fin 7) (k : Fin 6) :
      (form (f j) (v k)).natAbs = (Routing.matrix j k).natAbs := by
    have eq := table_abs n m (t j) (ht j) (tc j) _ (cols j k).1
    rw [hj j,(cols j k).2] at eq
    exact eq
  have d (i k : Fin 6) : form (v i) (v k) = 0 := by
    obtain ⟨_,_,sub,_,ind,_⟩ := layoutFacts m.layout
    have hi := (cols 0 i).1
    have hk := (cols 0 k).1
    have no : cross (name c i) (name c k) = false := by
      simpa using List.all_eq_true.mp (List.all_eq_true.mp ind _ hi) _ hk
    have eq := m.meets _ (sub hi) _ (sub hk)
    rw [if_neg (by simp [no])] at eq
    exact Int.natAbs_eq_zero.mp
      ((a.absolute (le_trans (le_of_eq eq) (by decide))).trans eq)
  obtain ⟨s,sg,bal⟩ := BaseTests.orient f v h d
  have inj : ∀ i k : Fin 6, name c i = name c k → i = k := by
    rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  let dir := fun p : ℕ => if h : ∃ k : Fin 6, name c k = p then s h.choose else 1
  have eq (i : Fin 6) : dir (name c i) = s i := by
    have u : ∃ k : Fin 6, name c k = name c i := ⟨i,rfl⟩
    rw [show dir (name c i) = s u.choose from dif_pos u,inj u.choose i u.choose_spec]
  refine ⟨dir,fun p => ?_,?_⟩
  · dsimp only [dir]
    split
    · exact sg _
    · exact Or.inl rfl
  · have law : (fun k : Fin 6 => dir (name c k) • v k) = (fun k => s k • v k) :=
      funext (fun k => by rw [eq k])
    change let w := fun k : Fin 6 => dir (name c k) • v k
           w 0 + w 1 + w 2 = 0 ∧ w 3 + w 4 = w 0 ∧ w 5 = w 1 + w 3
    rw [law]
    exact bal

#print axioms choose_cuffs

/-- Once the cuffs are oriented, the sign at one crossing fixes
each non-cuff's orientation on the entire support. -/
theorem directions_of_balance (n : Primitive.Named g c q) (m : Match a g c q rank)
    (dir : ℕ → ℤ) (sg : ∀ p ∈ c, Mark.Sign (dir p)) (bal : CuffBalance a c rank dir)
    (t : ℕ) (ht : t ∈ g) (tc : t ∉ c) :
    ∃ e : ℤ, Mark.Sign e ∧ ∀ p ∈ c,
      form (e • a.v (rank t)) (dir p • a.v (rank p)) = flow c (circuitOf c t) p := by
  let j := circuitOf c t
  let side := fun p => dir p • a.v (rank p)
  have abs (p : ℕ) (hp : p ∈ c) :
      (form (a.v (rank t)) (side p)).natAbs = (flow c j p).natAbs := by
    dsimp only [side]
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,table_abs n m t ht tc p hp]
    rcases sg _ hp with z|z <;> simp [z,j]
  obtain ⟨hp,hh⟩ := (Routing.columns n).2.2 j
  obtain ⟨e,sign,pos⟩ := BaseTests.normalizeLeft _ _ ((abs _ hp).trans (by rw [hh]; rfl))
  refine ⟨e,sign,?_⟩
  let y := e • a.v (rank t)
  let r := fun k => form y (side (name c k))
  obtain ⟨u,v,w⟩ := bal
  have h0 : r 0 + r 1 + r 2 = 0 := by
    simpa only [map_add,map_zero] using congrArg (form y) u
  have h1 : r 3 + r 4 = r 0 := by
    simpa only [map_add] using congrArg (form y) v
  have h2 : r 5 = r 1 + r 3 := by
    simpa only [map_add] using congrArg (form y) w
  have off (k : Fin 6) (h : Routing.matrix j k = 0) : r k = 0 := by
    have col := (Routing.columns n).2.1 j k
    have z := abs _ col.1
    rw [col.2,h] at z
    dsimp only [r,y]
    rw [map_zsmul form,app_z,Int.natAbs_eq_zero.mp z,smul_zero]
  obtain ⟨s0,s1,s2,s3,s4,s5⟩ := Routing.unique j r h0 h1 h2 off pos
  intro p hp'
  obtain ⟨k,rfl⟩ := (Routing.columns n).1 p hp'
  change r k = flow c j (name c k)
  rw [((Routing.columns n).2.1 j k).2]
  fin_cases k
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5

/-- The signed incidence table for all thirteen curves, with one choice
of direction for each of the six cuffs, follows from Match alone. -/
theorem simultaneous_directions (n : Primitive.Named g c q) (m : Match a g c q rank) :
    ∃ dir : ℕ → ℤ, (∀ p, Mark.Sign (dir p)) ∧ CuffBalance a c rank dir ∧
    ∀ t ∈ g, t ∉ c → ∃ e : ℤ, Mark.Sign e ∧ ∀ p ∈ c,
      form (e • a.v (rank t)) (dir p • a.v (rank p)) = flow c (circuitOf c t) p := by
  obtain ⟨dir,sg,bal⟩ := choose_cuffs n m
  exact ⟨dir,sg,bal,directions_of_balance n m dir (fun p _ => sg p) bal⟩

#print axioms simultaneous_directions
end
end Klein.Pants.Weave.Paving
