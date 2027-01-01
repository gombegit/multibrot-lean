/- Every actual smooth continuous physical path from outside a Jordan
ring's outer disk to its inner compact filled set contains a true
reverse affine crossing, and its metric length is no greater for
every measurable metric. No symbolic collar crossing is assumed. -/
module
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.ActualPhysicalAnnularWidth

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualSmoothSubsegmentLength GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualPhysicalCrossingSubsegment
set_option maxHeartbeats 7000000

/-- Genuine first inner contact and last outer departure along a
continuous path with the two actual endpoint memberships. -/
theorem actual_closed_path_ring_subinterval {U K:Set ℂ} (hU:IsOpen U) (hK:IsClosed K) (hNest:K⊆U)
    {g:ℝ→ℂ} (gc:ContinuousOn g (Icc (0:ℝ) 1)) (h0:g 0∉U) (h1:g 1∈K):
    ∃p q:ℝ,0≤p∧p<q∧q≤1∧g p∈frontier U∧g q∈K∧MapsTo g (Ioo p q) (U\K):=by
  let A:=Icc (0:ℝ) 1∩g ⁻¹' K
  have hAc:IsCompact A:=isCompact_Icc.of_isClosed_subset (gc.preimage_isClosed_of_isClosed isClosed_Icc hK) inter_subset_left
  have hAn:A.Nonempty:=⟨1,⟨by simp,h1⟩⟩
  obtain ⟨q,hq,hMin⟩:=hAc.exists_isMinOn hAn continuous_id.continuousOn
  have hq0:0<q:=by
    rcases hq.1.1.eq_or_lt with he|he
    · exact False.elim (h0 (he.symm ▸ hNest hq.2))
    · exact he
  let B:=Icc (0:ℝ) q∩g ⁻¹' Uᶜ
  have gc':ContinuousOn g (Icc (0:ℝ) q):=gc.mono (Icc_subset_Icc_right hq.1.2)
  have hBc:IsCompact B:=isCompact_Icc.of_isClosed_subset (gc'.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  have hBn:B.Nonempty:=⟨0,⟨⟨le_rfl,hq0.le⟩,h0⟩⟩
  obtain ⟨p,hp,hMax⟩:=hBc.exists_isMaxOn hBn continuous_id.continuousOn
  have hpq:p<q:=by
    refine lt_of_le_of_ne hp.1.2 ?_
    intro he
    exact hp.2 (he.symm ▸ hNest hq.2)
  have hMap:MapsTo g (Ioo p q) (U\K):=by
    intro t ht;constructor
    · by_contra hn
      exact (not_lt_of_ge (hMax (show t∈B from ⟨⟨hp.1.1.trans ht.1.le,ht.2.le⟩,hn⟩))) ht.1
    · intro hMem
      exact (not_lt_of_ge (hMin (show t∈A from ⟨⟨hp.1.1.trans ht.1.le,ht.2.le.trans hq.1.2⟩,hMem⟩))) ht.2
  have hSub:Icc p q⊆Icc (0:ℝ) 1:=Icc_subset_Icc hp.1.1 hq.1.2
  have hc:ContinuousOn g (closure (Ioo p q)):=by rw [closure_Ioo hpq.ne];exact gc.mono hSub
  have hUMap:MapsTo g (Ioo p q) U:=fun t ht=>(hMap ht).1
  have hCl:MapsTo g (closure (Ioo p q)) (closure U):=hUMap.closure_of_continuousOn hc
  have hpCl:p∈closure (Ioo p q):=by rw [closure_Ioo hpq.ne];exact ⟨le_rfl,hpq.le⟩
  exact ⟨p,q,hp.1.1,hpq,hq.1.2,by rw [hU.frontier_eq];exact ⟨hCl hpCl,hp.2⟩,hq.2,hMap⟩

/-- Literal proper reverse subcurve with exact metric-length overflow. -/
theorem actual_path_contains_physical_crossing {U K:Set ℂ} (hU:IsOpen U) (hK:IsClosed K) (hNest:K⊆U)
    {g:ℝ→ℂ} (gc:ContinuousOn g (Icc (0:ℝ) 1)) (gd:DifferentiableOn ℝ g Ipar)
    (h0:g 0∉U) (h1:g 1∈K) {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃δ∈physicalCross U K,length δ ρ≤length (smoothCurve g gd.continuousOn) ρ:=by
  obtain ⟨p,q,hp,hpq,hq,hFront,hInner,hMap⟩:=actual_closed_path_ring_subinterval hU hK hNest gc h0 h1
  let τ:ℝ→ℝ:=fun t=>q+t*(p-q)
  have hτ(t:ℝ)(ht:t∈Ipar):τ t∈Ioo p q:=by
    exact ⟨by dsimp [τ];nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hpq)],
      by dsimp [τ];nlinarith [mul_pos ht.1 (sub_pos.mpr hpq)]⟩
  have τc:Continuous τ:=by unfold τ;fun_prop
  have hT0:Tendsto τ (𝓝[>] (0:ℝ)) (𝓝[Icc (0:ℝ) 1] q):=by
    apply tendsto_nhdsWithin_iff.2
    have H:Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 (τ 0)):=(τc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa [τ] using H,?_⟩
    have hI:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar:=Ioo_mem_nhdsGT one_pos
    exact hI.mono fun t ht=>⟨hp.trans (hτ t ht).1.le,(hτ t ht).2.le.trans hq⟩
  have hT1:Tendsto τ (𝓝[<] (1:ℝ)) (𝓝[Icc (0:ℝ) 1] p):=by
    apply tendsto_nhdsWithin_iff.2
    have H:Tendsto τ (𝓝[<] (1:ℝ)) (𝓝 (τ 1)):=(τc.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa [τ] using H,?_⟩
    have hI:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar:=Ioo_mem_nhdsLT one_pos
    exact hI.mono fun t ht=>⟨hp.trans (hτ t ht).1.le,(hτ t ht).2.le.trans hq⟩
  have hg0:Tendsto (g∘τ) (𝓝[>] (0:ℝ)) (𝓝ˢ K):=by
    have h:𝓝 (g q)≤𝓝ˢ K:=by rw [←nhdsSet_singleton];exact nhdsSet_mono (singleton_subset_iff.2 hInner)
    have H:Tendsto g (𝓝[Icc (0:ℝ) 1] q) (𝓝 (g q)):=gc q ⟨hp.trans hpq.le,hq⟩
    exact (H.comp hT0).mono_right h
  have hg1:Tendsto (g∘τ) (𝓝[<] (1:ℝ)) (𝓝ˢ (frontier U)):=by
    have h:𝓝 (g p)≤𝓝ˢ (frontier U):=by rw [←nhdsSet_singleton];exact nhdsSet_mono (singleton_subset_iff.2 hFront)
    have H:Tendsto g (𝓝[Icc (0:ℝ) 1] p) (𝓝 (g p)):=gc p ⟨hp,hpq.le.trans hq⟩
    exact (H.comp hT1).mono_right h
  obtain ⟨sd,hLen⟩:=actual_smooth_reverse_subsegment_overflows gd hp hpq hq hρ
  exact ⟨smoothCurve _ sd.continuousOn,⟨g∘τ,sd,fun t ht=>hMap (hτ t ht),rfl,hg0,hg1⟩,hLen⟩

end GeneralMultibrot.ActualPhysicalCrossingSubsegment
