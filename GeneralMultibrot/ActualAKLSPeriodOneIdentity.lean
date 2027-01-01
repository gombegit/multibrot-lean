/- At the genuine initial full Julia return, choose the literal identity
model charts. This removes any artificial straightening ambiguity from
the no-renormalization-prefix recurrent branch. -/
module
public import GeneralMultibrot.ActualAKLSSharedNormalizedCharts
public import GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
public import GeneralMultibrot.ActualAKLSModelRotation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSSharedNormalizedCharts GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualAKLSPeriodOneIdentity

noncomputable def actual_identity_model_chart {d:ℕ}{hd:2≤d}{a:ℂ}
    (ha:a∈RepellingInfinite d)(T:TrackedReturn d hd a 1)(hK:littleFill T.L=filledJuliaSet d a):
    ModelChart T :=
  ⟨a,ha,id,T.L.U,rfl,continuous_id.continuousOn,fun _ _ _ _ h=>h,T.L.Uopen,
    littleFill_subset_U T.L,subset_rfl,fun z _=>by simp,
    by simpa using hK,fun W hW _=>by simpa using hW⟩

theorem actual_period_one_identity_shared_charts {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (S:StrongPairedReturn d hd a b 1)
    (hA:littleFill S.base.left.L=filledJuliaSet d a)
    (hB:littleFill S.base.right.L=filledJuliaSet d b):
    ∃C:SharedRelativeCharts S,
      C.Ca.a=a∧C.Cb.a=b∧C.Ca.J=id∧C.Cb.J=id∧
      ∃bA bB:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic C.Ca.J bA∧NoWanderingDomains.IsQCAnalytic C.Cb.J bB∧
        Tendsto (fun z:ℂ=>C.Ca.J z/z) (Bornology.cobounded ℂ) (𝓝 1)∧
        Tendsto (fun z:ℂ=>C.Cb.J z/z) (Bornology.cobounded ℂ) (𝓝 1):=by
  let Ca:=actual_identity_model_chart ha S.base.left hA
  let Cb:=actual_identity_model_chart hb S.base.right hB
  obtain ⟨C,hCa,hCb⟩:=actual_shared_relative_charts_of_supplied_models hd ha hb hCut S Ca Cb
  have hIdA:C.Ca.J=id:=by rw [hCa];rfl
  have hIdB:C.Cb.J=id:=by rw [hCb];rfl
  obtain ⟨b0,hb0⟩:=qc_affine (a:=1) one_ne_zero 0
  have hQ:NoWanderingDomains.IsQCAnalytic (id:ℂ→ℂ) b0:=by
    change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) b0
    simpa using hb0
  have hInf:Tendsto (fun z:ℂ=>id z/z) (Bornology.cobounded ℂ) (𝓝 1):=
    tendsto_const_nhds.congr' (eventually_ne_zero_cobounded.mono fun z hz=>(div_self hz).symm)
  exact ⟨C,by rw [hCa];rfl,by rw [hCb];rfl,hIdA,hIdB,b0,b0,hIdA.symm ▸ hQ,hIdB.symm ▸ hQ,
    hIdA.symm ▸ hInf,hIdB.symm ▸ hInf⟩

/-- In the literal identity model there is no residual degree symmetry:
the shared full-depth physical phase rotation is forced to be 1. -/
theorem actual_identity_model_phase_rotation_one {d:ℕ}(hd:2≤d){a b:ℂ}
    {S:StrongPairedReturn d hd a b 1}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hA:C.Ca.a=a)(hB:C.Cb.a=b)(hJA:C.Ca.J=id)(hJB:C.Cb.J=id)
    {ω:ℂ}(hRot:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):
    ω=1:=by
  obtain ⟨w,hw,v,hv,hNe⟩:=C.hTwo
  have hW:w∈physicalFullPulledPhases S.base.left 0 C.x:=base_phase_mem_all_depths
    (hA ▸ C.Ca.ha.1) C P hw 0
  have hLimA:Tendsto (fun t:ℝ=>globalPhi d hd a (rayPt (fun p=>globalChi d hd p.1 p.2) a w t))
      (𝓝[>]0) (𝓝 w):=by
    have h: Tendsto (fun t:ℝ=>((Real.exp t:ℝ):ℂ)*w) (𝓝[>]0) (𝓝 w):=by
      have h0:=((continuous_ofReal.comp Real.continuous_exp).continuousAt (x:=(0:ℝ))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).mul_const w
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ray_phi hd (globalChart d hd) (hA ▸ C.Ca.ha.1) hw.1 ht).symm
  have hLimB:Tendsto (fun t:ℝ=>globalPhi d hd b (rayPt (fun p=>globalChi d hd p.1 p.2) b w t))
      (𝓝[>]0) (𝓝 w):=by
    have h: Tendsto (fun t:ℝ=>((Real.exp t:ℝ):ℂ)*w) (𝓝[>]0) (𝓝 w):=by
      have h0:=((continuous_ofReal.comp Real.continuous_exp).continuousAt (x:=(0:ℝ))).tendsto
      simpa using (h0.mono_left nhdsWithin_le_nhds).mul_const w
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ray_phi hd (globalChart d hd) (hB ▸ C.Cb.ha.1) hw.1 ht).symm
  have hPA:P.Ha 0 w=w:=tendsto_nhds_unique (by simpa only [hA,hJA,id_eq] using P.HaLim 0 w hW) hLimA
  have hPB:P.Hb 0 w=w:=tendsto_nhds_unique (by simpa only [hB,hJB,id_eq] using P.HbLim 0 w hW) hLimB
  have he:=hRot 0 w hW
  rw [hPA,hPB] at he
  have hw0:w≠0:=norm_ne_zero_iff.1 (hw.1.trans_ne one_ne_zero)
  exact mul_right_cancel₀ hw0 (by rw [one_mul,←he])

end GeneralMultibrot.ActualAKLSPeriodOneIdentity
