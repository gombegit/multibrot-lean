/-  One common original Q and the literal finite grids at
all fine stages produce ONE calibrated F. Its actual finite
dictionary contains every canonical rank, all rotated seed
occurrences (next stage's complete raw fiber), the deepest
reserved seed, initial registered root arm, and all true E
classes. No extra model comparison is selected. -/
module
public import GeneralMultibrot.ActualB13OneCalibratedDictionaryFromOriginalStagePackets
public import GeneralMultibrot.ActualB13CanonicalFiniteComparisonInput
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
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 12000000

theorem actual_canonical_finite_dictionary_from_original_stage_packets
    {d N M l J:ℕ}(hd:2≤d)(hN:0<N)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb βQ:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    (hQQ:NoWanderingDomains.IsQCAnalytic Q βQ)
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
    (hp:∀n,Ta.p n=Tb.p n)(hM:∀n≤(l*J),Ta.p (n+1)≤M)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hPhB:∀n,phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B)
    {r:ℝ}(Term:∀j:Fin ((l*J)+1),OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q j.val (hp (j.val+1)) r)(hr1:r≤1)
    (Band:∀j:Fin ((l*J)+1),Fin (Ta.p (j.val+1))→OriginalRawRankBand hd a S.base.left.L)
    (Seed:Fin ((l*J)+1)→OriginalForwardRankSeed hd a S.base.left.L)(x':Fin ((l*J)+1)→ℂ)
    (hx':∀j,x' j∈littleFill S.base.right.L)
    (hSeed:∀j,(Seed j).A∈landingAngles d hd b (x' j))
    (hSeedA:∀j,Ja (Seed j).x=(Ta.cell (j.val+2)).y)(hSeedB:∀j,Jb (x' j)=(Tb.cell (j.val+2)).y)
    (hSeedLimA:∀j,Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (hSeedLimB:∀j,Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb
      (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Seed j).A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))
    (hFin:∀j,Finite (OriginalGridIndex (Band j) (Ta.p (j.val+1))))
    (G:∀j,OriginalGridRegistry (Band j) (Seed j) (Ta.p (j.val+1)))
    (hYFill:∀j i,Q ((G j).x i)∈littleFill S.base.right.L)
    (hYLand:∀j i,(G j).A i∈landingAngles d hd b (Q ((G j).x i)))
    (hYSafe:∀j i,Q ((G j).x i)∉positivePostcritical d b)
    (hYForward:∀j (i:Fin (Ta.p (j.val+1))),Q ((G j).x (Sum.inr i))=(criticalIter d b)^[N*i.val] (x' j))
    (hMark:∀k∈Icc (1:ℕ) M,Q (criticalOrbit d a (N*k))=criticalOrbit d b (N*k))
    (hRay:∀j i,∀t:ℝ,0<t→Q
      (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((G j).A i)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle ((G j).A i)) t)
    {R:ℝ}(hR:0<R)(hR1:R≤1)
    (hOuter:∀t≥R,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (FillA:Fin ((l*J)+1)→Set ℂ)
    (hMraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).m=N*Ta.p (j.val+1)-(N*(i.val+1)-1))
    (hYraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).y=(Band j ⟨0,Ta.p_pos _⟩).y)
    (hFraw:∀j (i:Fin (Ta.p (j.val+1))),(Band j i).F=(criticalIter d a)^[N*(i.val+1)] '' FillA j)
    (Yraw:Fin ((l*J)+1)→Set ℂ)(hYrawSub:∀j,Yraw j⊆littleFill S.base.right.L)
    (hRawMatchA:∀j,TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (Band j ⟨0,Ta.p_pos _⟩).R.x)
      (C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x))
    (hRawMatchB:∀j,TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (Yraw j) (C.Cb.J '' Yraw j))
    (hRawImageA:∀j,C.Ca.J '' range (Band j ⟨0,Ta.p_pos _⟩).R.x=range (TA j.val).census.v)
    (hRawImageB:∀j,C.Cb.J '' Yraw j=range (TB j.val).census.v)
    (hRawQ:∀j,Q '' range (Band j ⟨0,Ta.p_pos _⟩).R.x=Yraw j)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd C.Ca.a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd C.Cb.a (Tb.cell 1).y):
    Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J Control.δ ARoot):=by
  classical
  obtain ⟨F,Θ,hF,hExt,hMark',hRoot',hArm,hRank,hSeed',hDeepSeed,hE⟩:=
    actual_one_calibrated_dictionary_original_stage_packets hd hN ha hb C P hAligned Ja Jb Q hJa hJb
      hQA hQB hQQ hα hβ hInfA hInfB hCcap Control Sa Sb TA TB hp hM hPhase hPhA hPhB
      Term hr1 Band Seed x' hx' hSeed hSeedA hSeedB hSeedLimA hSeedLimB hFin G hYFill hYLand
      hYSafe hYForward hMark hRay hR hR1 hOuter FillA hMraw hYraw hFraw Yraw hYrawSub hRawMatchA
      hRawMatchB hRawImageA hRawImageB hRawQ hRa hRb
  exact ⟨{
    N:=M
    F:=F
    hF:=hF
    hM:=hM
    hMark:=hMark'
    hExt:=hExt
    hRoot:=hRoot'
    ι:=Σ j:Fin (l*J+1),OriginalGridIndex (Band j) (Ta.p (j.val+1))
    X:=fun j=>Ja ((G j.1).x j.2)
    Y:=fun j=>Jb (Q ((G j.1).x j.2))
    Θ:=Θ
    hArm:=hArm
    hRank:=hRank
    hSeed:=hSeed'
    hDeepSeed:=hDeepSeed
    hE:=hE
    }⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
