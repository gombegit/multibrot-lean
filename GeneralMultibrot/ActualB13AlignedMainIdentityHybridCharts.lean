/-  The SAME chosen global model charts satisfy (i) exact AE hybrid
differentiability, (ii) literal identity at the genuine full-fill
period-one start, (iii) exact all-depth pulled-phase alignment. Only
the target chart is rotated in the noninitial case, by the genuine
single (d−1)-root obtained from its complete phase family. -/
module
public import GeneralMultibrot.ActualAKLSSharedNormalizedChartsExactAE
public import GeneralMultibrot.ActualAKLSIdentityDividingCensus
public import GeneralMultibrot.ActualAKLSAlignedSharedCharts
public import GeneralMultibrot.ActualAKLSPhaseRotationRigidity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualAKLSIdentityDividingCensus
open GeneralMultibrot.ActualAKLSPeriodOneIdentity GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualAKLSPhaseRotationRigidity GeneralMultibrot.ActualAKLSAlignedSharedCharts
open GeneralMultibrot.ActualAKLSRotateHybridChart GeneralMultibrot.ActualAKLSSharedNormalizedCharts
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualMarkedMixedPhysicalTower GeneralMultibrot.ActualSatellitePortraitCard
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

theorem actual_main_identity_aligned_hybrid_charts {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:MixedState d hd a b):
    ∃C:SharedRelativeCharts A.2,∃P:PhaseFamily C,MainIdentity A C∧
      (∀j w,w∈physicalFullPulledPhases A.2.base.left j C.x→P.Ha j w=P.Hb j w)∧
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,∃α β:ℂ,
        NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
        α≠0∧β≠0∧Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α)∧
        Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β)∧
        (∀ᵐ z:ℂ,z∈littleFill A.2.base.left.L→DifferentiableAt ℂ C.Ca.J z)∧
        (∀ᵐ z:ℂ,z∈littleFill A.2.base.right.L→DifferentiableAt ℂ C.Cb.J z):=by
  classical
  rcases A with ⟨p,S⟩
  by_cases h:p=1∧littleFill S.base.left.L=filledJuliaSet d a∧littleFill S.base.right.L=filledJuliaSet d b
  · obtain ⟨hp,hA,hB⟩:=h
    subst p
    obtain ⟨C,hCa,hCb,hJA,hJB,bA,bB,hAQ,hBQ,hAi,hBi⟩:=
      actual_period_one_identity_shared_charts hd ha hb hCut S hA hB
    obtain ⟨P⟩:=actual_phase_family_exists hd ha hb C
    have hAligned(j:ℕ)(w:ℂ)(hw:w∈physicalFullPulledPhases S.base.left j C.x):P.Ha j w=P.Hb j w:=by
      have hW:=((full_pulled_phases_membership ha.1 S.base.left j).1 hw).1
      have h₁:=P.HaLim j w hw
      have h₂:=P.HbLim j w hw
      rw[hCa,hJA] at h₁
      rw[hCb,hJB] at h₂
      have hE:(fun t=>globalPhi d hd a (id (rayPt (fun p=>globalChi d hd p.1 p.2) a w t)))=ᶠ[𝓝[>] (0:ℝ)]
          (fun t=>globalPhi d hd b (id (rayPt (fun p=>globalChi d hd p.1 p.2) b w t))) :=by
        filter_upwards[self_mem_nhdsWithin] with t ht
        simp only[id_eq]
        rw[ray_phi hd (globalChart d hd) ha.1 hW ht,ray_phi hd (globalChart d hd) hb.1 hW ht]
      exact tendsto_nhds_unique (h₁.congr' hE) h₂
    have hHA:∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ C.Ca.J z:=by
      rw[hJA];exact Filter.Eventually.of_forall fun _ _=>differentiableAt_id
    have hHB:∀ᵐ z:ℂ,z∈littleFill S.base.right.L→DifferentiableAt ℂ C.Cb.J z:=by
      rw[hJB];exact Filter.Eventually.of_forall fun _ _=>differentiableAt_id
    exact ⟨C,P,fun _ _ _=>⟨hCa,hCb,hJA,hJB⟩,hAligned,bA,bB,1,1,hAQ,hBQ,one_ne_zero,one_ne_zero,hAi,hBi,hHA,hHB⟩
  · obtain ⟨C,bA,bB,α,β,hAQ,hBQ,hα,hβ,hAi,hBi,hHA,hHB⟩:=
      actual_shared_global_normalized_hybrid_charts_exists hd ha hb hCut S
    obtain ⟨P⟩:=actual_phase_family_exists hd ha hb C
    obtain ⟨ζ,hζN,hζ,hLabels⟩:=actual_all_depth_model_phase_rotation hd ha hb C P
      hAQ.1.1 hBQ.1.1 hα hβ hAi hBi
    have hζ0:ζ≠0:=norm_ne_zero_iff.1 (hζN.trans_ne one_ne_zero)
    have hInv:(ζ⁻¹)^(d-1)=1:=by rw[inv_pow,hζ,inv_one]
    obtain ⟨D,Q,hDa,hDb,hDJ,hDx,hDy,hDq,hAligned⟩:=actual_phase_aligned_shared_models hd ha hb C P hζ hLabels hBQ.1.1
    have hAQ':NoWanderingDomains.IsQCAnalytic D.Ca.J bA:=by rw[hDa];exact hAQ
    have hRotChart:(rotatedModelChart hInv C.Cb).J=D.Cb.J:=by funext z;exact (hDJ z).symm
    obtain ⟨bB',hBQ'⟩:=actual_rotated_model_QC hInv C.Cb hBQ
    rw[hRotChart] at hBQ'
    have hAi':Tendsto (fun z:ℂ=>D.Ca.J z/z) (cobounded ℂ) (𝓝 α):=by rw[hDa];exact hAi
    have hBi':Tendsto (fun z:ℂ=>D.Cb.J z/z) (cobounded ℂ) (𝓝 (ζ⁻¹*β)):=by
      refine (hBi.const_mul (ζ⁻¹)).congr ?_
      intro z;rw[hDJ,mul_div_assoc]
    have hHA':∀ᵐ z:ℂ,z∈littleFill S.base.left.L→DifferentiableAt ℂ D.Ca.J z:=by rw[hDa];exact hHA
    have hHB':∀ᵐ z:ℂ,z∈littleFill S.base.right.L→DifferentiableAt ℂ D.Cb.J z:=by
      have hFn:D.Cb.J=fun z=>ζ⁻¹*C.Cb.J z:=funext hDJ
      rw[hFn]
      filter_upwards[hHB] with z hz hzK
      exact (hz hzK).const_mul _
    exact ⟨D,Q,fun hp hA hB=>False.elim (h ⟨hp,hA,hB⟩),hAligned,bA,bB',α,ζ⁻¹*β,
      hAQ',hBQ',hα,mul_ne_zero (inv_ne_zero hζ0) hβ,hAi',hBi',hHA',hHB'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
