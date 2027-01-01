/-  Actual finite original physical stage packets give one Q, one original registry, and the canonical model dictionary. No Q or terminal paths are supplied as inputs. -/
module
public import GeneralMultibrot.ActualB13OneCalibratedDictionaryFromOriginalStagePackets
public import GeneralMultibrot.ActualB13AllOriginalStageRegistriesOneQ
public import GeneralMultibrot.ActualB13CanonicalDictionaryFromOriginalGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualAKLSMarkedRayLift GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 12000000

theorem actual_canonical_dictionary_from_one_Q_producer
    {d N Q₀ l J:ℕ}(hd:2≤d)(hN:0<N)(hQ₀:0<Q₀)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:Indistinguishable d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (Bornology.cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (Bornology.cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb Hphys m Hg Cg Hlink C' Cx:ℝ}
    {Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {Va:RetainedB8Tower Ta C.Ca.ha Hphys m Hg Cg}{Vb:RetainedB8Tower Tb C.Cb.ha Hphys m Hg Cg}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (hp:∀n,Ta.p n=Tb.p n)(hPM:∀j:Fin (l*J+1),Ta.p (j.val+1)≤Ta.p (l*J+1))
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hPhB:∀n,phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B)
    (κ «λ»:Fin (l*J+1)→Type)(hκ:∀j,Finite (κ j))(hLambdaArg:∀j,Finite («λ» j))
    (Ma:∀j,TrueFiniteRelativeMarks S.base.left C.Ca (κ j))
    (Mb:∀j,TrueFiniteRelativeMarks S.base.right C.Cb («λ» j))
    (hκn:∀j,Nonempty (κ j))(hLambdaArgn:∀j,Nonempty («λ» j))
    (hPh:∀j,range (Ma j).phase=range (Mb j).phase)
    (hMa:∀j,range (Ma j).qa=⋃x∈marks d C.Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (j.val+1),phases d hd C.Ca.a x)
    (hMb:∀j,range (Mb j).qa=⋃x∈marks d C.Cb.a Tb.p₀ Tb.q Tb.y Tb.X₀ (j.val+1),phases d hd C.Cb.a x)
    (hOld:∀j,range (Ma j).phase⊆eventualPhaseSet d 0 Q₀)
    (Band:∀j:Fin (l*J+1),Fin (Ta.p (j.val+1))→OriginalRawRankBand hd a S.base.left.L)
    (Mate:∀j i,OriginalRankBandMate S.base.right.L (Band j i) (Ta.p (j.val+1)))
    (Seed:Fin ((l*J)+1)→OriginalForwardRankSeed hd a S.base.left.L)(x':Fin ((l*J)+1)→ℂ)
    (hx':∀j,x' j∈littleFill S.base.right.L)
    (hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j))
    (hSeedA:∀j,Ja (Seed j).x=(Ta.cell (j.val+2)).y)(hSeedB:∀j,Jb (x' j)=(Tb.cell (j.val+2)).y)
    (hSeedLimA:∀j,Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (hSeedLimB:∀j,Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (FillA:Fin ((l*J)+1)→Set ℂ)
    (hMraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).m=N*Ta.p (j.val+1)-(N*(i.val+1)-1))
    (hYraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).y=(Band j ⟨0,Ta.p_pos _⟩).y)
    (hFraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).F=(criticalIter d a)^[N*(i.val+1)] '' FillA j)
    (hYrawSub:∀j,range (Mate j ⟨0,Ta.p_pos _⟩).R.x⊆littleFill S.base.right.L)
    (hRawMatchA:∀j,TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (Band j ⟨0,Ta.p_pos _⟩).R.x)
      (C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x))
    (hRawMatchB:∀j,TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (range (Mate j ⟨0,Ta.p_pos _⟩).R.x) (C.Cb.J '' range (Mate j ⟨0,Ta.p_pos _⟩).R.x))
    (hRawImageA:∀j,C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x=range (TA j.val).census.v)
    (hRawImageB:∀j,C.Cb.J '' range (Mate j ⟨0,Ta.p_pos _⟩).R.x=range (TB j.val).census.v)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd C.Ca.a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd C.Cb.a (Tb.cell 1).y):
    Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J Control.δ ARoot):=by

  classical
  obtain ⟨G,hFin,Q,βQ,hQQ,r,hr,hr1,hHigh,hMark,hYFill,hYLand,hYSafe,hRawQ,hYForward,hRay,⟨Term⟩⟩:=
    actual_all_original_stage_registries_one_Q hd hN hQ₀ Ext hExt ha hb hCut
      S.base.left S.base.right C.Ca C.Cb Ja Jb hJa hJb Ta Tb hp hPM
      κ «λ» hκ hLambdaArg Ma Mb hκn hLambdaArgn hPh hMa hMb hOld Band Mate Seed x' hx' hSeed
  let Yraw (j:Fin (l*J+1)):=range (Mate j ⟨0,Ta.p_pos _⟩).R.x
  have hM:∀n≤l*J,Ta.p (n+1)≤Ta.p (l*J+1):=fun n hn=>hPM ⟨n,Nat.lt_succ_of_le hn⟩
  have hOuter:∀t≥r,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
    intro t ht θ
    exact hHigh (phaseAngle θ) (norm_phaseAngle θ) t ht
  exact actual_canonical_finite_dictionary_from_original_stage_packets hd hN ha hb C P hAligned Ja Jb Q hJa hJb
    hQA hQB hQQ hα hβ hInfA hInfB hCcap Control Sa Sb TA TB hp hM hPhase hPhA hPhB
    Term hr1 Band Seed x' hx' hSeed hSeedA hSeedB hSeedLimA hSeedLimB hFin G hYFill hYLand hYSafe hYForward
    hMark hRay hr hr1 hOuter FillA hMraw hYraw hFraw Yraw hYrawSub hRawMatchA hRawMatchB hRawImageA hRawImageB
    (fun j=>hRawQ j ⟨0,Ta.p_pos _⟩) hRa hRb

end GeneralMultibrot.ActualNormalizedFilledEnd
