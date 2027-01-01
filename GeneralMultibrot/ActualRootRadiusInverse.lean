/- Exact continuous inverse of the degree-d normalized width.
Reparameterizes each physical arm without changing any orbit mark. -/
module
public import GeneralMultibrot.SatellitePrescribedAttractingModel
public import GeneralMultibrot.SatelliteCriticalRadiusInjective
public import GeneralMultibrot.ActualRootTwoArmGlue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.SatelliteCriticalRadiusInjective GeneralMultibrot.BasinCriticalRadius
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1500000

lemma actual_radius_strictAnti : StrictAntiOn radius (Icc (0:ℝ) 1):=by
  intro x hx y hy hxy
  unfold radius
  apply (div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])).2
  nlinarith

lemma actual_radius_range {q:ℝ}(hq:q∈Icc (0:ℝ) 1):radius q∈Icc (0:ℝ) 1:=by
  unfold radius
  exact ⟨div_nonneg (by linarith [hq.2]) (by linarith [hq.1]),(div_le_iff₀ (by linarith [hq.1])).2 (by linarith [hq.1])⟩

theorem actual_chartRadius_strictAnti {d:ℕ}(hd:2≤d):
    StrictAntiOn (chartRadius d) (Icc (0:ℝ) 1):=by
  intro x hx y hy hxy
  have hr:=actual_radius_range hx
  have hs:=actual_radius_range hy
  have hlt:=actual_radius_strictAnti hx hy hxy
  have hM:=actual_criticalMultiplier_strictMonoOn hd hs hr hlt
  have hNon:0≤criticalMultiplier d (radius y):=by
    unfold criticalMultiplier
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg hs.1 _)) (by exact (sum_pos (by omega:d>0) hs.1).le)
  have hD:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
  unfold chartRadius widthParam
  rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact Real.rpow_lt_rpow hNon hM (by positivity)

theorem actual_width_inverse {d:ℕ}(hd:2≤d){Q:ℝ}(hQ:0<Q)(hQ1:Q<1):
    ∃ W:ℝ→ℝ,ContinuousOn W (Icc (chartRadius d Q) 1) ∧
      W (chartRadius d Q)=Q ∧ W 1=0 ∧
      (∀ r∈Icc (chartRadius d Q) 1,W r∈Icc 0 Q ∧ chartRadius d (W r)=r) :=by
  have hsub:Icc (0:ℝ) Q⊆Icc (-1:ℝ) 1:=fun q hq=>⟨by linarith [hq.1],hq.2.trans hQ1.le⟩
  have hC:ContinuousOn (chartRadius d) (Icc 0 Q):=(chartRadius_continuous_closed hd).mono hsub
  have hanti:=actual_chartRadius_strictAnti hd
  have hinj:InjOn (chartRadius d) (Icc 0 Q):=hanti.injOn.mono (Icc_subset_Icc_right hQ1.le)
  have he:∀ r:ℝ,∃ q:ℝ,r∈Icc (chartRadius d Q) 1→q∈Icc 0 Q∧chartRadius d q=r:=by
    intro r
    by_cases hr:r∈Icc (chartRadius d Q) 1
    · have hx:r∈Icc (chartRadius d Q) (chartRadius d 0):=by simpa [chartRadius_zero hd] using hr
      obtain ⟨q,hq,he⟩:=intermediate_value_Icc' hQ.le hC hx
      exact ⟨q,fun _=>⟨hq,he⟩⟩
    · exact ⟨0,fun h=>False.elim (hr h)⟩
  choose W hW using he
  have hQm:chartRadius d Q∈Icc (chartRadius d Q) 1:=⟨le_rfl,(chartRadius_nonzero hd (by rwa [abs_of_pos hQ]) hQ.ne').1.2.le⟩
  have h1m:(1:ℝ)∈Icc (chartRadius d Q) 1:=⟨hQm.2,le_rfl⟩
  refine ⟨W,?_,hinj (hW _ hQm).1 ⟨hQ.le,le_rfl⟩ (hW _ hQm).2,
    hinj (hW _ h1m).1 ⟨le_rfl,hQ.le⟩ ((hW _ h1m).2.trans (chartRadius_zero hd).symm),hW⟩
  intro r hr
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (by filter_upwards [self_mem_nhdsWithin] with r' hr' using (hW r' hr').1) ?_
  intro w hw hcl
  refine hinj hw (hW r hr).1 ?_
  obtain ⟨F,hF,hFu⟩:=mapClusterPt_iff_ultrafilter.1 hcl
  have hT:Tendsto W F (𝓝[Icc 0 Q] w):=tendsto_nhdsWithin_iff.2 ⟨hFu,by
    filter_upwards [hF self_mem_nhdsWithin] with r' hr' using (hW r' hr').1⟩
  have hT' := (hC w hw).tendsto.comp hT
  have hId:Tendsto (fun r':ℝ=>r') F (𝓝 r):=tendsto_id'.2 (hF.trans nhdsWithin_le_nhds)
  have heq:chartRadius d w=r:=tendsto_nhds_unique (hT'.congr' (by
    filter_upwards [hF self_mem_nhdsWithin] with r' hr' using (hW r' hr').2)) hId
  exact heq.trans (hW r hr).2.symm

lemma actual_closed_chart_eqOn {f g:ℂ→ℂ}(hf:ContinuousOn f (closedBall 0 1))
    (hg:ContinuousOn g (closedBall 0 1))(h:EqOn f g (ball 0 1)):EqOn f g (closedBall 0 1):=by
  intro z hz
  have hcl:z∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ one_ne_zero]
  haveI:NeBot (𝓝[ball (0:ℂ) 1] z):=mem_closure_iff_nhdsWithin_neBot.1 hcl
  have htF: Tendsto f (𝓝[ball (0:ℂ) 1] z) (𝓝 (f z)):=(hf z hz).tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  have htG: Tendsto g (𝓝[ball (0:ℂ) 1] z) (𝓝 (g z)):=(hg z hz).tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  exact tendsto_nhds_unique (htF.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using h hw)) htG

end GeneralMultibrot.ActualMotionQuasisymmetry
