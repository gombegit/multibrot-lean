/- The bounded injective disk-coordinate lift of a literal annular
strip has at most one finite endpoint limit along two actual
approaches to the same ordinary real mark. No globally continuous
boundary extension is assumed. Reconstructed proof, unverified. -/
module
public import GeneralMultibrot.ActualB13StripRealBoundary
public import GeneralMultibrot.CanonicalAccessInverseUniqueness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalQuadCore
open scoped ENNReal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_strip_unique_approach_landing {h : ℝ} (hh : 0<h)
    {L : ℂ→ℂ} (hLd : DifferentiableOn ℂ L (S h))
    (hLm : MapsTo L (S h) (ball (0:ℂ) 1)) (hLi : InjOn L (S h))
    {x : ℝ} {γ η : ℝ→ℂ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hγc : ContinuousOn γ (Ioo 0 a)) (hηc : ContinuousOn η (Ioo 0 b))
    (hγm : MapsTo γ (Ioo 0 a) (S h)) (hηm : MapsTo η (Ioo 0 b) (S h))
    (hγx : Tendsto γ (𝓝[>] 0) (𝓝 (x:ℂ))) (hηx : Tendsto η (𝓝[>] 0) (𝓝 (x:ℂ)))
    {u v : ℂ} (hγu : Tendsto (L∘γ) (𝓝[>] 0) (𝓝 u))
    (hηv : Tendsto (L∘η) (𝓝[>] 0) (𝓝 v)) : u=v := by
  let F := L∘ds h
  have hFd : DifferentiableOn ℂ F (ball (0:ℂ) 1) := hLd.comp (ds_diff h) (fun z hz=>ds_mem hh hz)
  have hFi : InjOn F (ball (0:ℂ) 1) := by
    intro z hz w hw e
    have H := hLi (ds_mem hh hz) (ds_mem hh hw) e
    exact (cs_ds hh hz).symm.trans ((congrArg (cs h) H).trans (cs_ds hh hw))
  have hFB : IsBounded (F '' ball (0:ℂ) 1) := isBounded_ball.subset
    (image_subset_iff.2 (hLm.comp fun z hz=>ds_mem hh hz))
  have hfin := TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
    (fun z hz=>hFd.differentiableAt (isOpen_ball.mem_nhds hz))
    isOpen_ball.measurableSet.nullMeasurableSet hFi hFB
  have clamp (c:ℝ) (hc:0<c) :
      Continuous (fun t:ℝ=>min t (c/2)) ∧
      MapsTo (fun t:ℝ=>min t (c/2)) (Ioi 0) (Ioo 0 c) ∧
      (fun t:ℝ=>min t (c/2)) =ᶠ[𝓝[>]0] id := by
    refine ⟨continuous_id.min continuous_const,?_,?_⟩
    · intro t ht
      exact ⟨lt_min ht (half_pos hc),(min_le_right _ _).trans_lt (half_lt_self hc)⟩
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hc)] with t ht
      exact min_eq_left ht.2.le
  obtain ⟨hαc,hαm,hαe⟩:=clamp a ha
  obtain ⟨hβc,hβm,hβe⟩:=clamp b hb
  let γ' := fun t:ℝ=>cs h (γ (min t (a/2)))
  let η' := fun t:ℝ=>cs h (η (min t (b/2)))
  have hγc' : ContinuousOn γ' (Ioi 0) := (cs_diff hh).continuousOn.comp
    (hγc.comp hαc.continuousOn hαm) (hγm.comp hαm)
  have hηc' : ContinuousOn η' (Ioi 0) := (cs_diff hh).continuousOn.comp
    (hηc.comp hβc.continuousOn hβm) (hηm.comp hβm)
  have hγm' : ∀t>0,γ' t∈ball (0:ℂ) 1 := fun t ht=>cs_mem hh (hγm (hαm ht))
  have hηm' : ∀t>0,η' t∈ball (0:ℂ) 1 := fun t ht=>cs_mem hh (hηm (hβm ht))
  have hγx' : Tendsto γ' (𝓝[>] 0) (𝓝 (cs h (x:ℂ))) :=
    ((actual_cs_real_continuous (h:=h) x).tendsto.comp hγx).congr'
      (hαe.mono (fun t ht=>by simp only[γ',id_eq,Function.comp_apply] at *;rw[ht]))
  have hηx' : Tendsto η' (𝓝[>] 0) (𝓝 (cs h (x:ℂ))) :=
    ((actual_cs_real_continuous (h:=h) x).tendsto.comp hηx).congr'
      (hβe.mono (fun t ht=>by simp only[η',id_eq,Function.comp_apply] at *;rw[ht]))
  have hγu' : Tendsto (F∘γ') (𝓝[>] 0) (𝓝 u) := by
    refine hγu.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha,hαe] with t ht he
    change L (γ t)=L (ds h (cs h (γ (min t (a/2)))))
    rw [show min t (a/2)=t from he,ds_cs hh (hγm ht)]
  have hηv' : Tendsto (F∘η') (𝓝[>] 0) (𝓝 v) := by
    refine hηv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb,hβe] with t ht he
    change L (η t)=L (ds h (cs h (η (min t (b/2)))))
    rw [show min t (b/2)=t from he,ds_cs hh (hηm ht)]
  exact unique_landing_in_disk_collar isOpen_ball hFd hfin
    (actual_cs_real_norm (h:=h) x) one_pos (fun _ _=>inter_subset_left)
    hγc' hηc' hγm' hηm' hγx' hηx' hγu' hηv'

end GeneralMultibrot.ActualNormalizedFilledEnd
