import ADrawBalance

/-! # Recovering the oriented pants equations from signed incidences

The three triangles through vertex zero meet the opposite three cuffs
in a unit matrix. Testing against these six curves detects every homology
class. The triangles themselves need not be pairwise disjoint. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace BaseTests

def tests (a b c u v w : Coordinates) : Coordinates →+ Coordinates where
  toFun x := ![form x u, form x v, form x w, form a x, form b x, form c x]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' := by intros; funext i; fin_cases i <;> simp

/-- Pairings against three isotropic classes and three dual classes
suffice. First prescribe the three intersections with the cuffs, then
correct the other three by adding cuff classes. -/
theorem detect (a b c u v w : Coordinates)
    (au : form a u = 1) (av : form a v = 0) (aw : form a w = 0)
    (bu : form b u = 0) (bv : form b v = 1) (bw : form b w = 0)
    (cu : form c u = 0) (cv : form c v = 0) (cw : form c w = 1)
    (uu : form u u = 0) (uv : form u v = 0) (uw : form u w = 0)
    (vu : form v u = 0) (vv : form v v = 0) (vw : form v w = 0)
    (wu : form w u = 0) (wv : form w v = 0) (ww : form w w = 0) :
    Function.Injective (tests a b c u v w) := by
  apply IsNoetherian.injective_of_surjective_endomorphism (tests a b c u v w).toIntLinearMap
  intro y
  let t := y 0 • a + y 1 • b + y 2 • c
  have tu : form t u = y 0 := by simp only [t,map_add,AddMonoidHom.add_apply,map_zsmul,app_z,au,bu,cu]; simp
  have tv : form t v = y 1 := by simp only [t,map_add,AddMonoidHom.add_apply,map_zsmul,app_z,av,bv,cv]; simp
  have tw : form t w = y 2 := by simp only [t,map_add,AddMonoidHom.add_apply,map_zsmul,app_z,aw,bw,cw]; simp
  let x := t + (y 3 - form a t) • u + (y 4 - form b t) • v + (y 5 - form c t) • w
  refine ⟨x, ?_⟩
  change tests a b c u v w x = y
  funext i
  simp only [tests,AddMonoidHom.coe_mk,ZeroHom.coe_mk,x,map_add,AddMonoidHom.add_apply,
    map_zsmul,app_z,au,av,aw,bu,bv,bw,cu,cv,cw,
    uu,uv,uw,vu,vv,vw,wu,wv,ww,tu,tv,tw]
  fin_cases i <;> simp

theorem relations (f : Fin 7 → Coordinates) (v : Fin 6 → Coordinates)
    (h : ∀ j k, form (f j) (v k) = Routing.matrix j k)
    (d : ∀ i k, form (v i) (v k) = 0) :
    v 0 + v 1 + v 2 = 0 ∧ v 3 + v 4 = v 0 ∧ v 5 = v 1 + v 3 := by
  have inj := detect (f 0) (f 1) (f 2) (v 3) (v 4) (v 5)
    (h 0 3) (h 0 4) (h 0 5) (h 1 3) (h 1 4) (h 1 5) (h 2 3) (h 2 4) (h 2 5)
    (d 3 3) (d 3 4) (d 3 5) (d 4 3) (d 4 4) (d 4 5) (d 5 3) (d 5 4) (d 5 5)
  refine ⟨inj ?_,inj ?_,inj ?_⟩ <;>
    funext i <;> fin_cases i <;> simp [tests,h,d] <;> decide

end BaseTests

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

/-- The six cuffs and three triangle probes need no prescribed pants
boundary relations once the intersection table has been read. -/
theorem balance_of_incidence (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (h : ∀ j : Fin 7, ∀ p ∈ c, form (D.ab (B.start j)) (B.side p) = flow c j p) :
    Routing.Balanced B := by
  let tours : Tours D c rank :=
    ⟨B.start,B.dir,B.sign,B.stem,fun j hj => h ⟨j,hj⟩⟩
  have col := (Routing.columns n).2.1
  apply BaseTests.relations (fun j => D.ab (B.start j)) (fun k => B.side (name c k))
  · exact fun j k => (h j _ (col j k).1).trans (col j k).2
  · exact fun i k => tours.disjoint m (col 0 i).1 (col 0 k).1

#print axioms balance_of_incidence
end
end Klein.Pants.Weave.Paving
