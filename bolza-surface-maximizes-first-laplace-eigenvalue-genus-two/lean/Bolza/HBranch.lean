import HDevelop

/-! # Descent of the two-sheet uniformization to a projective atlas -/
namespace Bolza.Crossing.BranchLifts
open Metric Filter Topology Projective Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {f : ℂ → ℂ}
    {L : ℂ × ℂ → X} (b : BranchLifts p f L) (c : Centered p) (e : Exchange p f L)
include c e

theorem chart {z : ℂ} {y Z : ℂ → ℂ} {o : X} (a : ContinuousAt Z z)
    (h : Z z ∈ ball (0:ℂ) 1) (d : ContinuousAt y z) (n : y z ≠ 0)
    (s : ∀ᶠ w in 𝓝 z, y w^2 = f w) (l : ∀ᶠ w in 𝓝 z, p o (Z w) = L (w,y w)) :
    ∃ g : Fractional, g.c*Z z+g.d ≠ 0 ∧ b.Z z =ᶠ[𝓝 z] g.act ∘ Z := by
  have m : f z ≠ 0 := by rw [← s.self_of_nhds]; exact pow_ne_zero _ n
  obtain ⟨v,r,_,k,t,w⟩ := b.regular z m
  exact related c e (x:=id) a v.continuousAt h r d k.continuousAt n s t l w

theorem overlap (z : ℂ) (n : f z ≠ 0) :
    ∀ᶠ w in 𝓝 z, ∃ g : Fractional, g.c*b.Z z w+g.d ≠ 0 ∧
      b.Z w =ᶠ[𝓝 w] g.act ∘ b.Z z := by
  obtain ⟨a,r,_,d,s,l⟩ := b.regular z n
  have small : ∀ᶠ w in 𝓝 z, b.Z z w ∈ ball (0:ℂ) 1 :=
    a.continuousAt (isOpen_ball.mem_nhds (by rw [r]; exact mem_ball_self one_pos))
  have nz : b.y z z ≠ 0 := fun h => n (by rw [← s.self_of_nhds,h]; norm_num)
  filter_upwards [a.eventually_analyticAt,small,d.eventually_analyticAt,
    d.continuousAt.eventually_ne nz,s.eventually_nhds,l.eventually_nhds] with w i j k m u v
  exact b.chart c e i.continuousAt j k.continuousAt m u v

theorem puncture {x : ℂ → ℂ} (hyp : Ramified p f L x) : OverBranch f b.Z x := by
  obtain ⟨o,U,y,a,r,d,h⟩ := hyp
  refine ⟨U,a,d,?_⟩
  have small : ∀ᶠ w in 𝓝 (0:ℂ), U w ∈ ball (0:ℂ) 1 :=
    a.continuousAt (isOpen_ball.mem_nhds (by rw [r]; exact mem_ball_self one_pos))
  have localH : ∀ᶠ w in 𝓝[≠] (0:ℂ), ∀ᶠ t in 𝓝 w,
      y t^2 = f (x t) ∧ p o (U t) = L (x t,y t) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr h,self_mem_nhdsWithin] with w m n
    filter_upwards [eventually_nhdsWithin_iff.mp m,isOpen_compl_singleton.mem_nhds n] with v j d
    exact (j d).2.2.2
  filter_upwards [h,localH,small.filter_mono nhdsWithin_le_nhds,
    a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w h' k m u
  obtain ⟨i,j,n,s,_⟩ := h'
  have v : f (x w) ≠ 0 := by rw [← s]; exact pow_ne_zero _ n
  obtain ⟨A,r,_,D,S,Q⟩ := b.regular (x w) v
  refine ⟨v,?_⟩
  apply reverse_related (V:=b.Z (x w) ∘ x) u.continuousAt
  exact related c e (x:=x) (Y:=b.y (x w) ∘ x) u.continuousAt
    (A.continuousAt.comp i) m r j (D.continuousAt.comp i) n
    (k.mono fun _ j => j.1) (i.eventually S) (k.mono fun _ j => j.2) (i.eventually Q)

def atlas (c : Centered p) (e : Exchange p f L)
    (fin : ∀ a, f a = 0 → Ramified p f L (fun t => a+t^2))
    (inf : Ramified p f L (fun t => (t^2)⁻¹)) : GermAtlas f where
  Z := b.Z
  hol z h := (b.regular z h).1
  regular z h := (b.regular z h).2.2.1
  overlap := b.overlap c e
  finite a h := b.puncture c e (fin a h)
  infinity := b.puncture c e inf

end
end Bolza.Crossing.BranchLifts
