import HSheetScale
import RealCurveCharts

/-! Local uniqueness and openness of a nonramified graph in the
quintic. The other root is separated by the nonzero ordinate. -/
namespace Bolza.Crossing.Sheet
open MeasureTheory Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

private theorem twice_ne {w : ℂ} (h : w ≠ 0) : w + w ≠ 0 := by
  rw [← two_mul]
  exact mul_ne_zero (by norm_num) h

theorem root_unique {f g h : ℂ → ℂ} {z : ℂ} (cg : ContinuousAt g z)
    (ch : ContinuousAt h z) (e : g z = h z) (n : h z ≠ 0)
    (rg : ∀ᶠ v in 𝓝 z, g v ^ 2 = f v) (rh : ∀ᶠ v in 𝓝 z, h v ^ 2 = f v) :
    g =ᶠ[𝓝 z] h := by
  have ne : g z + h z ≠ 0 := by rw [e]; exact twice_ne n
  filter_upwards [rg,rh,(cg.add ch).eventually_ne ne] with v a b c
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (a.trans b.symm)).resolve_right
    (fun eq => c (by rw [eq,neg_add_cancel]))

theorem graph_nhds {Y : Geo.Quintic} {z : ℂ} {y : ℂ → ℂ} {S : Set ℂ}
    (h : S ∈ 𝓝 z) (c : ContinuousAt y z) (n : y z ≠ 0)
    (r : ∀ q ∈ S, y q ^ 2 = Y.f q) :
    (fun q => Y.aff (q,y q)) '' S ∈ 𝓝 (Y.aff (z,y z)) := by
  let a : Geo.Quintic.locusOf Y.f := ⟨(z,y z),r z (mem_of_mem_nhds h)⟩
  let u : Geo.Quintic.locusOf Y.f → ℂ := fun v => v.val.1
  let v : Geo.Quintic.locusOf Y.f → ℂ := fun v => v.val.2
  have cu : Continuous u := continuous_fst.comp continuous_subtype_val
  have cv : Continuous v := continuous_snd.comp continuous_subtype_val
  have d : ContinuousAt (fun b => v b + y (u b)) a :=
    cv.continuousAt.add (c.comp (x:=a) cu.continuousAt)
  have ne : v a + y (u a) ≠ 0 := twice_ne n
  change _ ∈ 𝓝 (Y.front a)
  rw [← Y.front_open.map_nhds_eq a,mem_map]
  filter_upwards [(cu.tendsto a) h,d.eventually_ne ne] with b hb hn
  have e : y (u b) ^ 2 = v b ^ 2 := (r _ hb).trans (show v b ^ 2 = Y.f (u b) from b.property).symm
  have eq := (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_right
    (fun k => hn (by rw [k,add_neg_cancel]))
  exact ⟨u b,hb,by dsimp only; rw [eq]; rfl⟩

#print axioms root_unique
#print axioms graph_nhds
end
end Bolza.Crossing.Sheet
