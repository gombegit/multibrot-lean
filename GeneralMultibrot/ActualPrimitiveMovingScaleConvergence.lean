/- Reconstructed joint local uniform critical-value normalization.
A moving similarity is handled in the product filter; no convergence
on a larger fixed global polynomial domain is postulated. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open Bornology
open scoped Uniformity
namespace GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
set_option maxHeartbeats 2200000

/-- The elementary product-filter form, independent of QC normal
families; definitionally the same as MatingJointLimits.Joint. -/
def Joint (F:ℕ→ℂ→ℂ)(G:ℂ→ℂ)(z:ℂ):Prop:=
  Tendsto (fun u:ℕ × ℂ =>F u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G z))

lemma Joint.at {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}{z:ℂ}(h:Joint F G z)
    {ι:Type*}{l:Filter ι}{n:ι→ℕ}{w:ι→ℂ}(hn:Tendsto n l atTop)(hw:Tendsto w l (𝓝 z)):
    Tendsto (fun i=>F (n i) (w i)) l (𝓝 (G z)):=h.comp (hn.prodMk hw)

theorem actual_joint_local_on {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}{U:Set ℂ}
    (hG:ContinuousOn G U)(h:∀z∈U,Joint F G z):
    TendstoLocallyUniformlyOn F G atTop U:=by
  rw[tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have h1:Tendsto (fun u:ℕ × ℂ =>G u.2) (atTop ×ˢ 𝓝[U]z) (𝓝 (G z)):=
    (hG z hz).tendsto.comp tendsto_snd
  have h2:Tendsto (fun u:ℕ × ℂ =>F u.1 u.2) (atTop ×ˢ 𝓝[U]z) (𝓝 (G z)):=
    (h z hz).mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))

theorem actual_joint_of_locally_uniform_on_open {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}{O:Set ℂ}
    (hO:IsOpen O)(hG:ContinuousOn G O)(hF:TendstoLocallyUniformlyOn F G atTop O):
    ∀z∈O,Joint F G z:=by
  intro z hz
  have h: Tendsto (fun u:ℕ × ℂ =>(G u.2,F u.1 u.2)) (atTop ×ˢ 𝓝 z) (𝓤 ℂ):=
    hO.tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hF z hz
  have h1:Tendsto (fun u:ℕ × ℂ =>G u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G z)):=
    (hG.continuousAt (hO.mem_nhds hz)).tendsto.comp tendsto_snd
  refine Metric.tendsto_nhds.2 fun ε hε=>?_
  filter_upwards[h (Metric.dist_mem_uniformity (half_pos hε)),
    Metric.tendsto_nhds.1 h1 (ε/2) (half_pos hε)] with u h2 h3
  have h2:dist (G u.2) (F u.1 u.2)<ε/2:=h2
  linarith[dist_triangle_left (F u.1 u.2) (G z) (G u.2)]

theorem actual_moving_scale_convergence {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}{O N:Set ℂ}
    (hO:IsOpen O)(hG:ContinuousOn G O)(hF:TendstoLocallyUniformlyOn F G atTop O)
    {b:ℕ→ℂ}{a:ℂ}(hb:Tendsto b atTop (𝓝 a))(ha:a≠0)
    (hMap:MapsTo (fun z:ℂ=>a*z) N O):
    TendstoLocallyUniformlyOn (fun j z=>F j (b j*z)/b j) (fun z=>G (a*z)/a) atTop N:=by
  apply actual_joint_local_on ((hG.comp (continuous_const.mul continuous_id).continuousOn hMap).div_const _)
  intro z hz
  have h1:Tendsto (fun u:ℕ × ℂ =>b u.1) (atTop ×ˢ 𝓝 z) (𝓝 a):=hb.comp tendsto_fst
  have h2:Tendsto (fun u:ℕ × ℂ =>b u.1*u.2) (atTop ×ˢ 𝓝 z) (𝓝 (a*z)):=h1.mul tendsto_snd
  exact ((actual_joint_of_locally_uniform_on_open hO hG hF _ (hMap hz)).at tendsto_fst h2).div h1 ha
/-- A moving nonzero complex similarity preserves every fixed compact
subset of the original open source eventually. -/
theorem actual_moving_scale_compact_source {b:ℕ→ℂ}{a:ℂ}
    (hb:Tendsto b atTop (𝓝 a)){O C:Set ℂ}(hO:IsOpen O)(hC:IsCompact C)
    (hMap:MapsTo (fun z:ℂ=>a*z) C O):
    ∀ᶠ j in atTop,MapsTo (fun z:ℂ=>b j*z) C O:=by
  let K:=(fun z:ℂ=>a*z) ''C
  have hK:IsCompact K:=hC.image (continuous_const.mul continuous_id)
  obtain ⟨r,hr,hR⟩:=hK.exists_cthickening_subset_open hO hMap.image_subset
  obtain ⟨B,hB⟩:=hC.isBounded.exists_norm_le
  let A:=max 1 B
  have hA:0<A:=zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards[Metric.tendsto_nhds.1 hb (r/A) (div_pos hr hA)] with j hj z hz
  apply hR
  have hAz:a*z∈K:=mem_image_of_mem _ hz
  have hD:dist (b j*z) (a*z)≤r:=by
    rw[dist_eq_norm,←sub_mul,norm_mul]
    calc ‖b j-a‖*‖z‖≤(r/A)*A:=by
          exact mul_le_mul (by simpa[dist_eq_norm] using hj.le)
            ((hB z hz).trans (le_max_right _ _)) (norm_nonneg _) (div_nonneg hr.le hA.le)
      _=r:=div_mul_cancel₀ _ hA.ne'
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ hAz hD

end GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
