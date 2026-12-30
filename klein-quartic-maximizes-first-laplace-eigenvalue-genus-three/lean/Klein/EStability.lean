import ERepair
import ENear
import EIdentify
import ESix

/-! # Robustness under arbitrary twist perturbations
A violated face gives an essential loop whose additional length is at
most the sum of its three absolute twist errors.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {Y : Type} [MetricSpace Y] {p : Marking} {L ε : ℝ}

theorem face_bound (hw : ∀ i, width p i = 4*scale)
    {d : Fin 6 → Code} {δ : Fin 6 → ℝ} (hr : NearReads p d δ)
    (e : Glued p ≃ᵢ Y) (sys : SystolicBound Y L)
    (A B C : Port) (i j k : Fin 6) (hc : Circuit A B C i j k)
    (z : Triple) (hz : Works z (d i) (d j) (d k)) :
    L ≤ 3.91 + |δ i| + |δ j| + |δ k| := by
  obtain ⟨ab,bc,ca,nb,nc⟩ := hc
  obtain ⟨fa,fb,fc,price⟩ := hz
  obtain ⟨a,ai,ao,ac,ap⟩ := short_rod p hw A z.a
  obtain ⟨b,bi,bo,bd,bp⟩ := short_rod p hw B z.b
  obtain ⟨c,ci,co,cc,cp⟩ := short_rod p hw C z.c
  obtain ⟨r,ri,ro,rc,rp⟩ := repair p A B i _ _ _ _ (hw i) (hr i) ab fa
  obtain ⟨s,si,so,sc,sp⟩ := repair p B C j _ _ _ _ (hw j) (hr j) bc fb
  obtain ⟨t,ti,to_,tc,tp⟩ := repair p C A k _ _ _ _ (hw k) (hr k) ca fc
  obtain ⟨F,f,hF,hf,localF,foot⟩ := phase_test p A.1 (A.2+1)
  have flat (q : Strand (Glued p)) (hq : ∀ u, OnCuffs p (q.run u)) :
      Lifts F q (fun _ => 0) := by
    refine ⟨continuous_const,fun u => ?_⟩
    obtain ⟨m,o,x,hx⟩ := hq u
    obtain ⟨g,y,hy,_,eq⟩ := cuffCircle_rep p m o x
    rw [hx,eq]
    let P := terminal m o
    change F (place p P.1 g (rim P.2 (width p m) y)) = ((0:ℝ) : Phase)
    have he := foot P.1 P.2 g y
    rw [show edgeAt P.1 P.2 = m from terminal_edge m o] at he
    rw [localF,he hy,AddCircle.coe_zero]
    split
    · exact AddCircle.coe_period (1:ℝ)
    · exact AddCircle.coe_zero (1:ℝ)
  have lift (w : Fin 4) (q : Strand (Glued p)) (b' : Bool)
      (ht : ∀ u, ∃ x, q.run u = place p w b' x) : Lifts F q (f w ∘ q.run) := by
    refine ⟨(hf w).comp q.cont,fun u => ?_⟩
    obtain ⟨x,hx⟩ := ht u
    rw [Function.comp_apply,hx,localF]
  have H : changeOf (f A.1 ∘ a.run) + changeOf (f B.1 ∘ b.run) +
      changeOf (f C.1 ∘ c.run) = 1 := by
    simp only [hw] at foot
    simp only [changeOf,Function.comp_apply,ao,ai,bo,bi,co,ci,leave,enter]
    rw [foot _ _ _ _ (leave_mem _),foot _ _ _ _ (enter_mem _),
        foot _ _ _ _ (leave_mem _),foot _ _ _ _ (enter_mem _),
        foot _ _ _ _ (leave_mem _),foot _ _ _ _ (enter_mem _)]
    have ne : A.2 ≠ A.2 + 1 := (show ∀ q : Fin 3, q ≠ q+1 by decide) _
    simp [ne,nb,nc]
  have bound : L ≤ a.cost + r.cost + b.cost + s.cost + c.cost + t.cost :=
    six_lower sys (a.image e) (r.image e) (b.image e) (s.image e) (c.image e) (t.image e)
      (congrArg e (ao.trans ri.symm)) (congrArg e (ro.trans bi.symm))
      (congrArg e (bo.trans si.symm)) (congrArg e (so.trans ci.symm))
      (congrArg e (co.trans ti.symm)) (congrArg e (to_.trans ai.symm))
      _ (hF.comp e.symm.continuous) _ _ _
      ((lift _ _ _ ap).image e) ((flat _ rp).image e)
      ((lift _ _ _ bp).image e) ((flat _ sp).image e)
      ((lift _ _ _ cp).image e) ((flat _ tp).image e) H
  have le : (z.a.cents:ℝ) + z.b.cents + z.c.cents ≤ 391 := by exact_mod_cast price
  linarith only [le,ac,bd,cc,rc,sc,tc,bound]

theorem stable (h : NearFoot p ε) (e : Y ≃ᵢ Glued p)
    (sys : SystolicBound Y L) (margin : 3.91 + 3*ε < L) : NearCoherent p ε := by
  obtain ⟨d,δ,hr,he⟩ := h.reads
  apply near_coherent hr he
  have reg (A B C : Port) (i j k : Fin 6) (hc : Circuit A B C i j k) :
      RegularTriple (d i) (d j) (d k) := by
    rcases check_faces (d i) (d j) (d k) with ok | bad
    · exact ok
    · have le := face_bound h.hw hr e.symm sys A B C i j k hc _ bad
      linarith only [margin,le,he i,he j,he k]
  exact three_faces d
    (reg (0,0) (2,0) (1,2) 1 3 0 (by decide))
    (reg (0,1) (3,0) (2,2) 2 5 1 (by decide))
    (reg (0,2) (1,0) (3,2) 0 4 2 (by decide))

theorem stable_tiled (g : Segments Y) (t : Tiling p Y)
    (h : NearFoot p ε) (tol : ε ≤ 0.00864)
    (s : SystolicBound Y (8 * invCosh (1/2 + cos (2*π/7)))) :
    NearCoherent p ε := by
  rw [systole_formula] at s
  exact stable h (t.equivalence g) s (by linarith only [clearance,tol])

#print axioms face_bound
#print axioms stable
#print axioms stable_tiled
end
end Klein.Hexagonal.KleinMap
