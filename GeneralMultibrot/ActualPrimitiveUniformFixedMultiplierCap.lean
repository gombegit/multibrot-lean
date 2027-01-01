/- A fixed physical Green cap can be selected BEFORE taking a
same-multiplier subsequence, uniformly over all possible limit
hybrid charts with the fixed nonzero physical critical-value anchor.
Compactness of the finite nonzero target multiplier labels and
normalized QC compactness prevent the model collar from collapsing. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
public import GeneralMultibrot.ActualPrimitiveWeakGreenTrap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
namespace GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_uniform_fixed_multiplier_physical_cap {d:ℕ}(hd:2≤d)
    {F:Set ℂ}(hF:IsCompact F)(hF0:0∉F)
    {K N:Set ℂ}(hN:IsOpen N)(hKN:K⊆N)
    {y:ℂ}(H:ℂ≃ₜℂ)(hHMap:H ''K=filledJuliaSet d y)
    {x₀:ℂ}(hx₀:x₀≠0){Δ ξ:ℝ}(hξ:0<ξ):
    ∃e>0,{z:ℂ|greenPotential d y (H z)≤e}⊆N∧
      ∀a∈F,∀G:ℂ≃ₜℂ,IsQCGeometric G Δ→G 0=0→G x₀=a→
        G ''K=filledJuliaSet d a→
        ∀z,greenPotential d y (H z)≤e→ greenPotential d a (G z)<ξ:=by
  obtain ⟨t,ht,hRoom⟩:=actual_green_small_closed_cap hd H hHMap hN hKN
  have hClaim:∃e>0,∀a∈F,∀G:ℂ≃ₜℂ,IsQCGeometric G Δ→G 0=0→G x₀=a→
        G ''K=filledJuliaSet d a→
        ∀z,greenPotential d y (H z)≤e→ greenPotential d a (G z)<ξ:=by
    by_contra! hBad
    have hBadN(n:ℕ):∃a∈F,∃G:ℂ≃ₜℂ,IsQCGeometric G Δ∧G 0=0∧G x₀=a∧
        G ''K=filledJuliaSet d a∧∃z:ℂ,greenPotential d y (H z)≤1/((n:ℝ)+1)∧
        ξ≤greenPotential d a (G z):=hBad (1/((n:ℝ)+1)) (by positivity)
    choose a ha G hG hG0 hMark hMap z hz hB using hBadN
    obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
    obtain ⟨a₀,ha₀,hALim⟩:=hF.ultrafilter_le_nhds (l.map a)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall ha)))
    have haNon:a₀≠0:=fun he=>hF0 (he ▸ ha₀)
    have haN(n:ℕ):a n≠0:=fun he=>hF0 (he ▸ ha n)
    obtain ⟨G₀,hG₀,hG₀0,hGM,hJoint,hInv⟩:=actual_moving_anchors_QC_ultrafilter l
      hG hG0 (fun _=>x₀) a (fun _=>hx₀) haN hMark hx₀ haNon tendsto_const_nhds hALim
    let C:={w:ℂ|greenPotential d y (H w)≤1}
    have hC:IsCompact C:=actual_green_closed_cap_compact hd y H 1
    have hzC(n:ℕ):z n∈C:=(hz n).trans (by
      apply (div_le_one (by positivity:0<(n:ℝ)+1)).2
      linarith [show (0:ℝ)≤n by positivity])
    obtain ⟨z₀,hz₀C,hZLim⟩:=hC.ultrafilter_le_nhds (l.map z)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hzC)))
    have hHGreen:Continuous (fun w=>greenPotential d y (H w)):=
      (continuous_greenPotential d hd).comp (continuous_const.prodMk H.continuous)
    have hZero:greenPotential d y (H z₀)=0:=by
      have hL:=(hHGreen.tendsto z₀).comp hZLim
      have hU:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) l (𝓝 0):=
        tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
      exact le_antisymm (le_of_tendsto_of_tendsto hL hU (Eventually.of_forall hz))
        (greenPotential_nonneg d hd y _)
    have hzK:z₀∈K:=by
      have hM:H z₀∈filledJuliaSet d y:=(mem_filledJuliaSet_iff_green hd).2 hZero
      obtain ⟨w,hw,he⟩:=hHMap.symm ▸ hM
      exact H.injective he ▸ hw
    have hAt:Tendsto (fun n=>G n z₀) l (𝓝 (G₀ z₀)):=
      (hJoint z₀).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hAtG:=((continuous_greenPotential d hd).tendsto (a₀,G₀ z₀)).comp
      ((show Tendsto a l (𝓝 a₀) from hALim).prodMk_nhds hAt)
    have hAtZero:greenPotential d a₀ (G₀ z₀)=0:=tendsto_nhds_unique hAtG
      (tendsto_const_nhds.congr fun n=>
        (greenPotential_zero_of_mem_filled hd (hMap n ▸ mem_image_of_mem _ hzK)).symm)
    have hMove:Tendsto (fun n=>G n (z n)) l (𝓝 (G₀ z₀)):=
      (hJoint z₀).comp (tendsto_id.prodMk hZLim)
    have hMoveG:=((continuous_greenPotential d hd).tendsto (a₀,G₀ z₀)).comp
      ((show Tendsto a l (𝓝 a₀) from hALim).prodMk_nhds hMove)
    have hBadL:ξ≤greenPotential d a₀ (G₀ z₀):=ge_of_tendsto' hMoveG hB
    linarith
  obtain ⟨e,he,hE⟩:=hClaim
  refine ⟨min t e,lt_min ht he,?_,?_⟩
  · intro z hz
    change greenPotential d y (H z)≤min t e at hz
    exact hRoom (show greenPotential d y (H z)≤t from hz.trans (min_le_left _ _))
  · intro a ha G hG h0 hMark hMap z hz
    exact hE a ha G hG h0 hMark hMap z (hz.trans (min_le_right _ _))
end GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap
