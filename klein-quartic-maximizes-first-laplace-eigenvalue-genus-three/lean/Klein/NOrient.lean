import NBanks

/-! # One reversal orients every crossing curve
Two consecutive crossings of a closed curve share a piece. In a circuit no
two cuffs have the same source or the same sink, so the choice of direction
does not change along a curve, and circuits overlap in cuffs. -/
namespace Klein.Pants.Weave.Paving.Joint
open Box Box.Tetra Mark Pf Pf.Homology Short Primitive Primitive.Lifted Strip Hexagonal Hex Real
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {g c q : Mark.L} {rank : ℕ → ℕ} {J : Frames a} {label : C.Point → Fin 4}

namespace Labels
variable (L : Labels J c rank label) (n : Primitive.Named g c q) (m : Match C.surface g c q rank)

/-- The label entered at p by the circuit j in its reference direction. -/
def enter (j : Fin 7) (p : ℕ) : Fin 4 := L.into p (directions n m p*flow c j p)
def leave (j : Fin 7) (p : ℕ) : Fin 4 := L.into p (-(directions n m p*flow c j p))

def Good (j : Fin 7) (p : ℕ) : Prop := L.enter n m j p = (Rim.sink c j p).1

theorem unitProduct {j : Fin 7} {p : ℕ} (hp : p ∈ slots c j) :
    Mark.Sign (directions n m p*flow c j p) := by
  have hc := ((turns n).2.2 j).2 p hp
  have s := dir_unit n m ((layoutFacts m.layout).2.2.1 hc)
  exact signedDir s ((Rim.table n j p hp).2.1)

theorem two_ends {j : Fin 7} {p : ℕ} (hp : p ∈ slots c j) :
    (L.enter n m j p = (Rim.sink c j p).1 ∧ L.leave n m j p = (Rim.source c j p).1) ∨
    (L.enter n m j p = (Rim.source c j p).1 ∧ L.leave n m j p = (Rim.sink c j p).1) := by
  have hc := ((turns n).2.2 j).2 p hp
  have d := L.diff p hc
  obtain ⟨h₁,h₂⟩ := L.ends p hc
  obtain ⟨_,_,e⟩ := Joint.ends n j p hp
  rw [e] at h₁ h₂
  unfold enter leave into
  rcases unitProduct n m hp with s|s <;> rw [s] <;> norm_num <;>
    rcases h₁ with a|a <;> rcases h₂ with b|b <;> rw [a,b] at d ⊢ <;> simp_all

theorem sum_form {t p : ℕ} (ht : t ∈ g) (tc : t ∉ c) (hp : p ∈ itineraryOf c t) :
    directions n m t*form (C.v (rank t)) (C.v (rank p)) =
      directions n m p*flow c (circuitOf c t) p := by
  have hc := ((turns n).2.2 (circuitOf c t)).2 p hp
  have S : SignedTable C.surface g c rank (directions n m) :=
    Classical.choose_spec (signed_table n m)
  have r := S.reads t ht tc p hc
  have u := S.unit p ((layoutFacts m.layout).2.2.1 hc)
  rw [←r]
  have e : form (directions n m t • C.v (rank t)) (directions n m p • C.v (rank p)) =
      directions n m t*(directions n m p*form (C.v (rank t)) (C.v (rank p))) := by
    rw [map_zsmul form,map_zsmul]; simp [mul_comm,mul_left_comm,mul_assoc]
  change _ = directions n m p*form (directions n m t • C.v (rank t)) (directions n m p • C.v (rank p))
  rw [e]
  rcases u with h|h <;> rw [h] <;> ring

/-- Labels just after and just before a crossing, in the reference direction. -/
theorem passing {t p : ℕ} (ht : t ∈ g) (tc : t ∉ c) (hp : p ∈ itineraryOf c t) {r : ℝ}
    (hr : ∃ s, C.path (rank t) r = C.path (rank p) s) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ, 0 < δ → δ < η →
      label (C.path (rank t) (r+directions n m t*δ)) = L.enter n m (circuitOf c t) p ∧
      label (C.path (rank t) (r-directions n m t*δ)) = L.leave n m (circuitOf c t) p := by
  have sg := dir_unit n m ht
  have sg' : Mark.Sign (-directions n m t) := by rcases sg with h|h <;> rw [h] <;> simp [Mark.Sign]
  obtain ⟨x,x₀,hx⟩ := L.crossing n m ht tc hp hr sg
  obtain ⟨y,y₀,hy⟩ := L.crossing n m ht tc hp hr sg'
  have f := sum_form n m ht tc hp
  refine ⟨min x y,lt_min x₀ y₀,fun δ d₀ d₁ => ⟨?_,?_⟩⟩
  · rw [hx δ d₀ (d₁.trans_le (min_le_left _ _)),f]; rfl
  · have := hy δ d₀ (d₁.trans_le (min_le_right _ _))
    rw [neg_mul,f] at this
    rw [show r-directions n m t*δ = r+((-directions n m t : ℤ):ℝ)*δ by push_cast; ring,this]; rfl

include L in
/-- Consecutive crossings make the same choice. -/
theorem step (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) {t p k : ℕ}
    (ht : t ∈ g) (tc : t ∉ c) (hp : p ∈ itineraryOf c t) (hk : k ∈ itineraryOf c t)
    (b : Before (itineraryOf c t) (clockAt C rank c t (directions n m t)) p k) :
    L.Good n m (circuitOf c t) p ↔ L.Good n m (circuitOf c t) k := by
  have sg := dir_unit n m ht
  have A := portion n m sys short ht tc sg hp hk b
  set x := leftTime (itineraryOf c t) k (directions n m t) (l (rank t))
    (whenAt C rank c t (directions n m t) p)
  set y := whenAt C rank c t (directions n m t) k
  set e := directions n m t
  have ee : (e:ℝ)*e = 1 := by rcases sg with h|h <;> rw [h] <;> norm_num
  obtain ⟨η,h₀,h₁⟩ := L.passing n m ht tc hp A.start
  obtain ⟨θ,k₀,k₁⟩ := L.passing n m ht tc hk A.finish
  have gap := A.extent.1
  let δ := min (η/2) (e*(y-x)/2)
  let ε := min (θ/2) (e*(y-x)/2)
  have d₀ : 0 < δ := lt_min (half_pos h₀) (half_pos gap)
  have e₀ : 0 < ε := lt_min (half_pos k₀) (half_pos gap)
  have d₁ : δ ≤ e*(y-x)/2 := min_le_right _ _
  have e₁ : ε ≤ e*(y-x)/2 := min_le_right _ _
  have hu : x+e*δ ∈ interval e x y := by
    constructor
    · have : e*(x+e*δ) = e*x+δ := by linear_combination δ*ee
      rw [this]; linarith only [d₀]
    · have : e*(x+e*δ) = e*x+δ := by linear_combination δ*ee
      rw [this]; linarith only [d₁,gap]
  have hv : y-e*ε ∈ interval e x y := by
    constructor
    · have : e*(y-e*ε) = e*y-ε := by linear_combination -ε*ee
      rw [this]; linarith only [e₁,gap]
    · have : e*(y-e*ε) = e*y-ε := by linear_combination -ε*ee
      rw [this]; linarith only [e₀]
  have same : label (C.path (rank t) (x+e*δ)) = label (C.path (rank t) (y-e*ε)) := by
    letI := quotient a
    letI : TopologicalSpace (Fin 4) := ⊥
    letI : DiscreteTopology (Fin 4) := discreteTopology_bot _
    have hc : Continuous (C.path (rank t)) := by
      have h := (deck_cover J).continuous.comp (line_cont J (rank t))
      rwa [show down a ∘ line a (rank t) = C.path (rank t) from funext (down_line a _)] at h
    have lab : ContinuousOn (label ∘ C.path (rank t)) (interval e x y) :=
      L.continuous.comp hc.continuousOn (fun z hz => A.inside z hz.1 hz.2)
    exact (connected sg).constant lab hu hv
  rw [(h₁ δ d₀ ((min_le_left _ _).trans_lt (half_lt_self h₀))).1,
    (k₁ ε e₀ ((min_le_left _ _).trans_lt (half_lt_self k₀))).2] at same
  obtain ⟨far,_,_⟩ := Joint.ends n (circuitOf c t) p hp
  obtain ⟨s,o⟩ := far k hk A.different
  obtain ⟨_,np,_⟩ := Joint.ends n (circuitOf c t) p hp
  obtain ⟨_,nk,_⟩ := Joint.ends n (circuitOf c t) k hk
  unfold Good
  rcases L.two_ends n m hp with ⟨u,u'⟩|⟨u,u'⟩ <;> rcases L.two_ends n m hk with ⟨w,w'⟩|⟨w,w'⟩
  · simp [u,w]
  · exact absurd (u.symm.trans (same.trans w')) s
  · exact absurd (u.symm.trans (same.trans w')) o
  · rw [u,w]; exact iff_of_false np nk

theorem along (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) (j : Fin 7) :
    ∀ k ∈ slots c j, L.Good n m j k ↔ L.Good n m j ((slots c j).headD 0) := by
  classical
  obtain ⟨t,ht,tc,rfl⟩ := (routeFacts n).1 j
  let w := itineraryOf c t
  let f := clockAt C rank c t (directions n m t)
  have sg := dir_unit n m ht
  by_contra! bad
  obtain ⟨k₀,hk₀,b₀⟩ := bad
  let S := w.toFinset.filter fun k => ¬ (L.Good n m (circuitOf c t) k ↔
    L.Good n m (circuitOf c t) (w.headD 0))
  have memS (k : ℕ) : k ∈ S ↔ k ∈ w ∧ ¬ (L.Good n m (circuitOf c t) k ↔
    L.Good n m (circuitOf c t) (w.headD 0)) := by simp [S]
  obtain ⟨k,hk,least⟩ := Finset.exists_min_image S f ⟨k₀,(memS _).mpr ⟨hk₀,by tauto⟩⟩
  obtain ⟨kw,kb⟩ := (memS k).mp hk
  have kh : k ≠ w.headD 0 := by rintro h; exact kb (by rw [←h])
  obtain ⟨p,hp,b⟩ := previous_exists kw ⟨_,((turns n).2.2 (circuitOf c t)).1,kh.symm⟩
    (clock_head C rank c t _) (fun _ hi => (clock_range n m ht tc sg hi).1) (clock_inj n m ht tc sg)
  have lt : f p < f k := by
    have b' := b
    unfold Before at b'
    rw [if_neg kh] at b'
    exact b'.1
  have pg : L.Good n m (circuitOf c t) p ↔ L.Good n m (circuitOf c t) (w.headD 0) := by
    by_contra h
    exact absurd (least p ((memS p).mpr ⟨hp,h⟩)) (not_le.mpr lt)
  exact kb ((L.step n m sys short ht tc hp kw b).symm.trans pg)

/-- The choice at a cuff does not depend on the circuit. -/
theorem across {i j : Fin 7} {p : ℕ} (hi : p ∈ slots c i) (hj : p ∈ slots c j) :
    L.Good n m i p ↔ L.Good n m j p := by
  obtain ⟨_,ni,_⟩ := Joint.ends n i p hi
  obtain ⟨_,nj,_⟩ := Joint.ends n j p hj
  unfold Good
  rcases (turns n).1 i j p hi hj with ⟨f,s,o⟩|⟨f,s,o⟩
  · rw [s]; unfold enter; rw [f]
  · have e : L.enter n m i p = L.leave n m j p := by unfold enter leave; rw [f,mul_neg]
    rw [e,s]
    rcases L.two_ends n m hj with ⟨u,u'⟩|⟨u,u'⟩ <;> rw [u,u']
    · simp
    · exact iff_of_false nj.symm nj

/-- One global reversal gives the prescribed labels on both sides of every crossing. -/
theorem banks (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) :
    ∃ R : ℤ, Mark.Sign R ∧ (∀ j : Fin 7, ∀ p ∈ slots c j,
        L.into p (R*(directions n m p*flow c j p)) = (Rim.sink c j p).1) ∧
      ∀ t ∈ g, t ∉ c → BanksAt a rank c t (R*directions n m t) label := by
  let z := (slots c (0:Fin 7).val).headD 0
  have all (j : Fin 7) (p : ℕ) (hp : p ∈ slots c j) : L.Good n m j p ↔ L.Good n m 0 z := by
    obtain ⟨r,hr,h₀⟩ := (turns n).2.1 j
    exact (L.along n m sys short j p hp).trans ((L.along n m sys short j r hr).symm.trans
      ((L.across n m hr h₀).trans (L.along n m sys short 0 r h₀)))
  have small {η ε : ℝ} (h₀ : 0 < η) (e₀ : 0 < ε) : 0 < min η ε/2 ∧ min η ε/2 < η ∧ min η ε/2 < ε := by
    have := lt_min h₀ e₀
    exact ⟨half_pos this,(half_lt_self this).trans_le (min_le_left _ _),
      (half_lt_self this).trans_le (min_le_right _ _)⟩
  by_cases G : L.Good n m 0 z
  · have en (j : Fin 7) (p) (hp : p ∈ slots c j) := (all j p hp).mpr G
    have le (j : Fin 7) (p) (hp : p ∈ slots c j) : L.leave n m j p = (Rim.source c j p).1 := by
      rcases L.two_ends n m hp with h|h
      · exact h.2
      · exact absurd (h.1.symm.trans (en j p hp)) (Joint.ends n j p hp).2.1
    refine ⟨1,Or.inl rfl,fun j p hp => by rw [one_mul]; exact en j p hp,fun t ht tc => ?_⟩
    have ee : (directions n m t:ℝ)*directions n m t = 1 := by
      rcases dir_unit n m ht with h|h <;> rw [h] <;> norm_num
    rw [one_mul]
    refine ⟨L.continuous,fun p hp r hr ε e₀ => ?_,fun p hp r hr ε e₀ => ?_⟩ <;>
      obtain ⟨η,h₀,h⟩ := L.passing n m ht tc hp hr <;>
      obtain ⟨d₀,d₁,d₂⟩ := small h₀ e₀
    · refine ⟨r+directions n m t*(min η ε/2),?_,?_,(h _ d₀ d₁).1.trans (en _ p hp)⟩ <;>
        rw [show (directions n m t:ℝ)*(r+directions n m t*(min η ε/2)-r) = min η ε/2 by
          linear_combination (min η ε/2)*ee] <;> assumption
    · refine ⟨r-directions n m t*(min η ε/2),?_,?_,(h _ d₀ d₁).2.trans (le _ p hp)⟩ <;>
        rw [show (directions n m t:ℝ)*(r-(r-directions n m t*(min η ε/2))) = min η ε/2 by
          linear_combination (min η ε/2)*ee] <;> assumption
  · have bad (j : Fin 7) (p) (hp : p ∈ slots c j) :
        L.enter n m j p = (Rim.source c j p).1 ∧ L.leave n m j p = (Rim.sink c j p).1 := by
      rcases L.two_ends n m hp with h|h
      · exact absurd ((all j p hp).mp h.1) G
      · exact h
    refine ⟨-1,Or.inr rfl,fun j p hp => by rw [neg_one_mul]; exact (bad j p hp).2,fun t ht tc => ?_⟩
    have ee : (directions n m t:ℝ)*directions n m t = 1 := by
      rcases dir_unit n m ht with h|h <;> rw [h] <;> norm_num
    refine ⟨L.continuous,fun p hp r hr ε e₀ => ?_,fun p hp r hr ε e₀ => ?_⟩ <;>
      obtain ⟨η,h₀,h⟩ := L.passing n m ht tc hp hr <;>
      obtain ⟨d₀,d₁,d₂⟩ := small h₀ e₀
    · refine ⟨r-directions n m t*(min η ε/2),?_,?_,(h _ d₀ d₁).2.trans (bad _ p hp).2⟩ <;>
        rw [show ((-1*directions n m t:ℤ):ℝ)*(r-directions n m t*(min η ε/2)-r) = min η ε/2 by
          push_cast; linear_combination (min η ε/2)*ee] <;> assumption
    · refine ⟨r+directions n m t*(min η ε/2),?_,?_,(h _ d₀ d₁).1.trans (bad _ p hp).1⟩ <;>
        rw [show ((-1*directions n m t:ℤ):ℝ)*(r-(r+directions n m t*(min η ε/2))) = min η ε/2 by
          push_cast; linear_combination (min η ε/2)*ee] <;> assumption

#print axioms banks
end Labels
end
end Klein.Pants.Weave.Paving.Joint
