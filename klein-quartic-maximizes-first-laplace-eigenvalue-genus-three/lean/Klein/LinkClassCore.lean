import LinkCore

/-! The finite transport program first sums the 36 banks. The class
operator acts on that whole sum. Unfolding its entries requires only
the permutation identities for the actions which occur in the program. -/
namespace Klein.Column
open Finset Trial
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

private def edgeMat (s : ℕ) : Mat := integralMatrix (edge s) (edgeFields (edge s))
private def transportedEdge (s : ℕ) : Mat := transportSum (transporters s) true (edgeMat s)
private def bankMat : Mat :=
  addP (addP (transportedEdge 0) (transportedEdge 1)) (transportedEdge 2)

private def read (m : Mat) (i j : ℕ) := exactValue calibrated (mat m i j)

private theorem read_add (m n : Mat) (i j : ℕ) :
    read (addP m n) i j = read m i j + read n i j :=
  row_add calibrated m n (8*i+j)

private theorem fixed_eq (p : Bool) (i j : ℕ) :
    fixedMatrix p i j = read bankMat i j +
      classFactor p * read (transportSum class8 false bankMat) i j := by
  let n := transportSum class8 false bankMat
  have scale_eq : read (scale (Ball.param 9) n) i j = parameters 9 * read n i j := by
    change row calibrated (scale (Ball.param 9) n) (8*i+j) = _
    rw [row_scale,exact_param]
    rfl
  have pos : classFactor true = parameters 9 := by norm_num [classFactor,parameters]
  have neg : classFactor false = -parameters 9 := by norm_num [classFactor,parameters,neg_div]
  cases p with
  | false =>
    change read (subP bankMat (scale (Ball.param 9) n)) i j = _
    have sub : read (subP bankMat (scale (Ball.param 9) n)) i j =
        read bankMat i j - read (scale (Ball.param 9) n) i j :=
      row_sub calibrated _ _ _
    rw [sub,scale_eq,neg,neg_mul,sub_eq_add_neg]
  | true =>
    change read (addP bankMat (scale (Ball.param 9) n)) i j = _
    rw [read_add,scale_eq,pos]

private theorem enumerate {α : Type} (l : List α) (f : α → ℂ) (d : α) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l[i]?.getD d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,sum_range_succ',List.map_cons,List.sum_cons,ih]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD]
    rw [add_comm]

private theorem bank_order (f : ℕ × G → ℂ) :
    (banks.map f).sum =
      ((transporters 0).map (fun g => f (0,g))).sum +
      ((transporters 1).map (fun g => f (1,g))).sum +
      ((transporters 2).map (fun g => f (2,g))).sum := by
  simp only [banks,show List.range 3 = [0,1,2] by decide,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append,List.sum_append,List.map_map,Function.comp_def,add_assoc]

private theorem acts (s : ℕ) (hs : s < 3) (g : G) (hg : g ∈ transporters s) :
    g ∈ actions := by
  have h : (s,g) ∈ banks :=
    List.mem_flatMap.mpr ⟨s,List.mem_range.mpr hs,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(s,g),h,rfl⟩)

private theorem back_lt {g : G} (hg : g ∈ actions) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    (backward g i j).1 < 8 ∧ (backward g i j).2.1 < 8 :=
  ⟨(validAction g hg i hi).1,(validAction g hg j hj).1⟩

def PhaseLaw : Prop := ∀ (s i j n : ℕ) (positive : Bool),
  quadrature (stress s i j n positive).value =
    signedPhase positive n * quadrature (stress s i j 0 true).value

def EdgeLaw : Prop := ∀ (s i j : ℕ), i < 8 → j < 8 →
  exactValue calibrated (mat (integralMatrix (edge s) (edgeFields (edge s))) i j) =
    quadrature (stress s i j 0 true).value

def TransportLaw : Prop := ∀ (l : List G), (∀ g ∈ l, g ∈ actions) →
  ∀ (signed : Bool) (m : Mat) (i j : ℕ), i < 8 → j < 8 →
    exactValue calibrated (mat (transportSum l signed m) i j) =
    (l.map (fun g => signedPhase (!signed || g.sign) (backward g i j).2.2 *
      exactValue calibrated (mat m (backward g i j).1 (backward g i j).2.1))).sum

private def bankValue (i j : ℕ) (x : ℕ × G) :=
  let q := backward x.2 i j
  quadrature (stress x.1 q.1 q.2.1 q.2.2 x.2.sign).value

private theorem edge_sum (T : TransportLaw) (E : EdgeLaw) (P : PhaseLaw)
    (s : ℕ) (hs : s < 3) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    read (transportedEdge s) i j = ((transporters s).map (fun g => bankValue i j (s,g))).sum := by
  unfold read transportedEdge
  rw [T _ (acts s hs) true _ i j hi hj]
  congr 1
  apply List.map_congr_left
  intro g hg
  obtain ⟨u,v⟩ := back_lt (acts s hs g hg) hi hj
  simp only [Bool.not_true,Bool.false_or,edgeMat,E s _ _ u v,bankValue]
  exact (P _ _ _ _ _).symm

private theorem entry_formula (i j b u : ℕ) :
    stressFields i j b u =
      let x := banks[b]?.getD (0,default)
      let q := if u = 0 then (i,j,0) else backward (class8[u-1]?.getD default) i j
      let r := backward x.2 q.1 q.2.1
      stress x.1 r.1 r.2.1 (q.2.2+r.2.2) x.2.sign := by
  unfold stressFields
  generalize banks[b]?.getD (0,default) = x
  rcases x with ⟨s,g⟩
  generalize (if u = 0 then (i,j,0) else backward (class8[u-1]?.getD default) i j) = q
  rcases q with ⟨i',j',a⟩
  dsimp only

private theorem base (T : TransportLaw) (E : EdgeLaw) (P : PhaseLaw)
    (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    read bankMat i j = ∑ b ∈ range 36, quadrature (stressFields i j b 0).value := by
  have h : read bankMat i j = (banks.map (bankValue i j)).sum := by
    rw [bankMat,read_add,read_add,bank_order,
      edge_sum T E P 0 (by decide) i j hi hj,edge_sum T E P 1 (by decide) i j hi hj,
      edge_sum T E P 2 (by decide) i j hi hj]
  rw [h,enumerate _ _ (0,default),counts.1]
  apply sum_congr rfl
  intro b _
  simp only [bankValue,entry_formula,if_true,zero_add]

private def shift (g i j : ℕ) :=
  backward (class8[g]?.getD default) i j

private theorem class_entry (P : PhaseLaw) (i j b g : ℕ) :
    parameters 5 ^ (shift g i j).2.2 *
      quadrature (stressFields (shift g i j).1 (shift g i j).2.1 b 0).value =
    quadrature (stressFields i j b (g+1)).value := by
  simp only [entry_formula,shift,if_true,Nat.succ_ne_zero,if_false,
    Nat.add_sub_cancel,zero_add]
  rw [P,P _ _ _ (_+_) _]
  rw [← mul_assoc]
  congr 1
  simp only [signedPhase,pow_add]
  split <;> simp only [mul_neg]

private theorem class_part (T : TransportLaw) (E : EdgeLaw) (P : PhaseLaw)
    (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    read (transportSum class8 false bankMat) i j =
    ∑ g ∈ range 42, ∑ b ∈ range 36, quadrature (stressFields i j b (g+1)).value := by
  have hg : ∀ g ∈ class8, g ∈ actions := fun g h => List.mem_append_right _ h
  unfold read
  rw [T _ hg false _ i j hi hj,enumerate _ _ default,counts.2]
  apply sum_congr rfl
  intro g h
  have ht : g < class8.length := by rw [counts.2]; exact mem_range.mp h
  have hx : class8[g]?.getD default ∈ actions := by
    rw [List.getElem?_eq_getElem ht]
    exact hg _ (List.mem_of_getElem rfl)
  obtain ⟨u,v⟩ := back_lt hx hi hj
  change parameters 5 ^ (shift g i j).2.2 *
    read bankMat (shift g i j).1 (shift g i j).2.1 = _
  rw [base T E P (shift g i j).1 (shift g i j).2.1 u v,mul_sum]
  exact sum_congr rfl fun b _ => class_entry P i j b g

theorem class_of_laws (T : TransportLaw) (E : EdgeLaw) (P : PhaseLaw) :
    Trial.ClassIdentification := by
  intro p i hi j hj
  rw [fixed_eq,base T E P i j hi hj,class_part T E P i j hi hj,
    sum_comm (s:=range 42) (t:=range 36)]
  simp only [classSum,sum_add_distrib,mul_sum]

#print axioms class_of_laws
end
end Klein.Column
