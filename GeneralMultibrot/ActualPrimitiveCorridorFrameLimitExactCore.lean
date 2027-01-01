/- Identifying the entire framed filled set after boundary model
compactness. The old general frame-core completeness theorem handles
the genuine invariant full compact model, so extra trapped components
are ruled out. This is not a Hausdorff-filled-set limit assumption. -/
module
public import GeneralMultibrot.ActualPrimitiveCorridorFrameModelLimit
public import GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
public import GeneralMultibrot.ActualPrimitiveFrameCoreFill
public import GeneralMultibrot.ActualJuliaConnectivity
public import GeneralMultibrot.ActualCriticalPairPuzzleItinerary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualPrimitiveFrameCoreFill
open GeneralMultibrot.ActualPrimitiveCorridorFrameModelLimit GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary
namespace GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
set_option maxHeartbeats 1700000

theorem actual_corridor_frame_core_from_limit
    {d:ℕ}(hd:2≤d){G:ℂ→ℂ}(L:Frame d G)
    {a:ℂ}(haM:a∈multibrotSet d)
    {J₀ J':ℂ≃ₜℂ}
    (hJ00:J₀ 0=0)(hJ'0:J' 0=0)
    (hRoom:J₀.symm ''filledJuliaSet d a⊆L.U)
    (hImg:J' '' (J₀.symm ''filledJuliaSet d a)=filledJuliaSet d a)
    (hConj:∀z∈J₀.symm ''filledJuliaSet d a,J' (G z)=criticalIter d a (J' z)):
    fill L=J₀.symm ''filledJuliaSet d a:=by
  let K:=J₀.symm '' filledJuliaSet d a
  have hK:IsCompact K:=(isCompact_filledJuliaSet hd a).image J₀.symm.continuous
  have hKc:IsPreconnected K:=((connected_filledJulia_and_boundary hd haM).1.isPreconnected).image
    _ J₀.symm.continuous.continuousOn
  have hKf:IsPreconnected Kᶜ:=by
    change IsPreconnected (J₀.symm '' filledJuliaSet d a)ᶜ
    rw[←J₀.symm.image_compl]
    exact (filledJuliaSet_compl_connected hd a).isPreconnected.image _ J₀.symm.continuous.continuousOn
  have hZero:(0:ℂ)∈filledJuliaSet d a:=(mem_multibrotSet_iff_zero_mem_filled d a).1 haM
  obtain ⟨v,hv,hvL⟩:=actual_model_uniform_filled_anchor hd haM
  have hvN:v≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hvL))
  have hKn:K.Nontrivial:=⟨J₀.symm 0,mem_image_of_mem _ hZero,
    J₀.symm v,mem_image_of_mem _ hv,fun he=>hvN (J₀.symm.injective he).symm⟩
  have hK0:(0:ℂ)∈K:=⟨0,hZero,J₀.injective (by rw[J₀.apply_symm_apply,hJ00])⟩
  exact actual_frame_hybrid_core_fill hd L hK hKc hKf hKn hRoom hK0 hJ'0 hImg hConj

end GeneralMultibrot.ActualPrimitiveCorridorFrameLimitExactCore
