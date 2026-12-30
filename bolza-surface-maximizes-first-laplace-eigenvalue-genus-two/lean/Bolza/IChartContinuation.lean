import IChartRigidity

/-! # From an equality of germs to equality on the disk

Two disk maps with analytic centered lifts can agree on a punctured
neighborhood only if their lifted coordinates agree there. Consequently
the locus of equal germs is closed relative to the disk as well as open.
-/
namespace Bolza.Crossing.DiskMap
open Filter Topology Set Metric Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)

def Local (p : X → ℂ → X) (F : ℂ → X) :=
  ∀ t ∈ ball (0:ℂ) 1, ∃ u : ℂ → ℂ, AnalyticAt ℂ u t ∧ u t = 0 ∧
    ∀ᶠ z in 𝓝 t, F z = p (F t) (u z)

include c

theorem coincide [T2Space X] {F G : ℂ → X} (a : Local p F) (b : Local p G)
    (k : F =ᶠ[𝓝 0] G) : ∀ z ∈ ball (0:ℂ) 1, F z = G z := by
  let U := {t | F =ᶠ[𝓝 t] G}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr (fun _ h => Eventually.eventually_nhds h)
  have sub : ball (0:ℂ) 1 ⊆ U := by
    apply (convex_ball (0:ℂ) 1).isPreconnected.subset_of_closure_inter_subset op
      ⟨0,mem_ball_self one_pos,k⟩
    rintro t ⟨m,h⟩
    obtain ⟨u,f,i,r⟩ := a t h
    obtain ⟨v,g,j,s⟩ := b t h
    have cont (x : X) : ContinuousAt (p x) 0 := by
      obtain ⟨e,q,d⟩ := c.op x
      rw [← d]
      exact e.continuousAt q
    have L : ContinuousAt F t :=
      ((show ContinuousAt (p (F t)) (u t) by rw [i]; exact cont _).comp f.continuousAt).congr
        (EventuallyEq.symm r)
    have R : ContinuousAt G t :=
      ((show ContinuousAt (p (G t)) (v t) by rw [j]; exact cont _).comp g.continuousAt).congr
        (EventuallyEq.symm s)
    have same : F t = G t := by
      by_contra n
      obtain ⟨z,q,d⟩ := mem_closure_iff_nhds.mp m _ ((L.ne_iff_eventually_ne R).mp n)
      exact q (show F =ᶠ[𝓝 z] G from d).self_of_nhds
    rw [← same] at s
    rcases f.eventually_eq_or_eventually_ne g with e | e
    · exact (show F =ᶠ[𝓝 t] G by
        filter_upwards [r,s,e] with z q d a
        rw [q,d,a])
    · by_contra n
      obtain ⟨E,o,d⟩ := c.op (F t)
      have I : InjOn (p (F t)) E.source := d ▸ E.injOn
      have V := E.open_source.mem_nhds o
      have su : ∀ᶠ z in 𝓝 t, u z ∈ E.source := f.continuousAt (by rwa [i])
      have sv : ∀ᶠ z in 𝓝 t, v z ∈ E.source := g.continuousAt (by rwa [j])
      rw [eventually_nhdsWithin_iff] at e
      have w : ∀ᶠ z in 𝓝 t, z ∉ U := by
        filter_upwards [e,r,s,su,sv] with z nz q h l k
        intro hz
        exact nz (show z ≠ t from fun eq => n (eq ▸ hz))
          (I l k (q.symm.trans ((show F =ᶠ[𝓝 z] G from hz).self_of_nhds.trans h)))
      obtain ⟨_,neg,pos⟩ := mem_closure_iff_nhds.mp m _ w
      exact neg pos
  exact fun z hz => (show F =ᶠ[𝓝 z] G from sub hz).self_of_nhds

theorem shifted (x : X) {t : ℂ} (h : t ∈ ball (0:ℂ) 1) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u t ∧ u t = 0 ∧
    ∀ᶠ z in 𝓝 t, p x z = p (p x t) (u z) := by
  obtain ⟨r,_,b⟩ := c.move x t h
  refine ⟨shift t r,?_,shift_zero _ _,?_⟩
  · exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (shift_denom h h))
  · filter_upwards [isOpen_ball.mem_nhds h] with z hz
    exact (b z hz).symm

def Lifts (p : X → ℂ → X) (m : X → X) : Prop :=
  ∀ x, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = p (m x) (f z)

theorem global [CompactSpace X] [T2Space X] {m n : X → X} (l : Lifts p m)
    (b : Lifts p n) (h : Function.LeftInverse n m) (x : X) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1, m (p x z) = p (m x) (r*z) := by
  choose f F f0 k using l
  choose g G g0 q using b
  obtain ⟨r,u,v⟩ := rotation_of_left c F f0 k G g0 q h x
  refine ⟨r,u,coincide c (F := fun z => m (p x z)) (G := fun z => p (m x) (r*z)) ?_ ?_ v⟩
  · intro t ht
    obtain ⟨a,A,i,j⟩ := shifted c x ht
    have J : Tendsto a (𝓝 t) (𝓝 0) := by simpa only [i] using A.continuousAt.tendsto
    refine ⟨f (p x t) ∘ a,(show AnalyticAt ℂ (f (p x t)) (a t) by rw [i]; exact F _).comp A,
      by rw [Function.comp_apply,i,f0],?_⟩
    filter_upwards [j,J.eventually (k (p x t))] with z b s
    rw [b,Function.comp_apply,s]
  · intro t ht
    have rt : r*t ∈ ball (0:ℂ) 1 := by simpa [mem_ball,norm_mul,u] using ht
    obtain ⟨a,A,i,j⟩ := shifted c (m x) rt
    have B : AnalyticAt ℂ (fun z => r*z) t := by fun_prop
    exact ⟨_,A.comp B,i,B.continuousAt.eventually j⟩

#print axioms global
end
end Bolza.Crossing.DiskMap
