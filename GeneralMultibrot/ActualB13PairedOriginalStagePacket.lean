/-  Common physical Stage, both tracked exact fills, and the
literal fixed model Stage/Cell are retained together. The one
stage packet supplies all physical raw bands and complete actual
old-mark global match, not independent choices of model phases. -/
module
public import GeneralMultibrot.ActualB13PairedRelativeStageOldMarkPacket
public import GeneralMultibrot.ActualB13OriginalPairedStageBands
public import GeneralMultibrot.ActualB13BaseFiberFromLiteralBand
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCharacteristicGapWidth (phaseAngle_ne_of_strict_turn)
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets (ModelChart)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 8500000

theorem actual_paired_original_stage_packet {d N p q:ℕ}(hd:2≤d)(hN:0<N)(hp:0<p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    (Oa:TrackedReturn d hd a (N*p))(Ob:TrackedReturn d hd b (N*p))
    (Cha:TrackedReturn d hd a (N*(p*q)))(Chb:TrackedReturn d hd b (N*(p*q)))
    (hOa:littleFill Oa.L⊆littleFill A.L)(hOb:littleFill Ob.L⊆littleFill B.L)
    (hCha:littleFill Cha.L⊆littleFill Oa.L)(hChb:littleFill Chb.L⊆littleFill Ob.L)
    (S:Stage hd E a (N*p) q)(hbCopy:b∈S.copy)
    (hy:ExactPeriodicPoint d b y (N*p))
    (hYa:S.x∈criticalIter d a ''littleFill Cha.L)(hYb:y∈criticalIter d b ''littleFill Chb.L)
    (hU:S.A∈landingAngles d hd b y)(hV:S.B∈landingAngles d hd b y)
    (Sa:Stage hd E Ca.a p q)(Sb:Stage hd E Cb.a p q)
    (La:LittleReturn d Ca.a (p*q))(Lb:LittleReturn d Cb.a (p*q))
    (hFa:littleFill La=stageZeroSurvivor Sa Ca.a)(hFb:littleFill Lb=stageZeroSurvivor Sb Cb.a)
    (hIa:Ca.J '' littleFill Cha.L=littleFill La)(hIb:Cb.J '' littleFill Chb.L=littleFill Lb)
    {Ha Hb:ℝ}{Xa Xb:Set ℂ}(Ga:CellSystem hd Ca.a Ha La Xa)(Gb:CellSystem hd Cb.a Hb Lb Xb):
    let Va:=range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)-1] S.x)
    let Vb:=range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)-1] y)
    let Ma:=range (fun i:Fin p=>(criticalIter d Ca.a)^[i.val] Ga.y)
    let Mb:=range (fun i:Fin p=>(criticalIter d Cb.a)^[i.val] Gb.y)
    Va⊆littleFill A.L∧Vb⊆littleFill B.L∧Ca.J '' Va=Ma∧Cb.J '' Vb=Mb∧
      TrueGlobalMarkMatch hd a Ca.a Ca.J Va Ma∧TrueGlobalMarkMatch hd b Cb.a Cb.J Vb Mb∧
      Prod.fst '' actualRayLandingPairs hd a Va=Prod.fst '' actualRayLandingPairs hd b Vb∧
      Prod.fst '' actualRayLandingPairs hd a Va⊆eventualPhaseSet d 0 ((N*p)*q)∧
      Prod.fst '' actualRayLandingPairs hd b Vb⊆eventualPhaseSet d 0 ((N*p)*q)∧
      (∀i:Fin p,Ca.J ((criticalIter d a)^[N*(i.val+1)-1] S.x)=(criticalIter d Ca.a)^[i.val] Ga.y)∧
      (∀i:Fin p,Cb.J ((criticalIter d b)^[N*(i.val+1)-1] y)=(criticalIter d Cb.a)^[i.val] Gb.y)∧
      ∃Band:Fin (p*q)→OriginalRawRankBand hd a A.L,
      ∃Mate:∀i,OriginalRankBandMate B.L (Band i) (p*q),
        ∀i,(Band i).n=p*q∧(Band i).m=N*(p*q)-(N*(i.val+1)-1)∧
          (Band i).y=S.x∧(Band i).A=S.A∧(Band i).B=S.B∧(Band i).H=1∧
          (Mate i).y=y∧(Mate i).t=N*(i.val+1)-1∧(Mate i).k=i.val+1∧
          (Band i).F=(criticalIter d a)^[N*(i.val+1)] ''littleFill Cha.L∧
          (Mate i).F=(criticalIter d b)^[N*(i.val+1)] ''littleFill Chb.L∧
          (∃j:Fin d,(Band i).R.x j=(criticalIter d a)^[N*(i.val+1)-1] S.x)∧
          ∃j:Fin d,(Mate i).R.x j=(criticalIter d b)^[N*(i.val+1)-1] y:=by
  classical
  intro Va Vb Ma Mb
  have hNe:phaseAngle S.A≠phaseAngle S.B:=phaseAngle_ne_of_strict_turn S.AB S.B1
  obtain ⟨hVa,hVb,hIa',hIb',hMatchA,hMatchB,hP,hEnvA,hEnvB,hAnchA,hAnchB⟩:=
    actual_paired_relative_stage_old_mark_packet hd hN hp hq E hE ha hb hCut A B Ca Cb Ja Jb hJa hJb
      Oa Ob Cha Chb hOa hOb hCha hChb S.xExact hy hYa hYb S.aLeft S.aRight hU hV hNe S.AP S.AM
      Sa Sb La Lb hFa hFb hIa hIb Ga Gb
  have eA:range (fun i:Fin p=>(criticalIter d a)^[N*(i.val+1)] ((criticalIter d a)^[N*p-1] S.x))=Va:=by
    dsimp[Va];congr 1;funext i;exact actual_original_relative_value_residue hN hp S.xExact.periodic.2 i.val
  have eB:range (fun i:Fin p=>(criticalIter d b)^[N*(i.val+1)] ((criticalIter d b)^[N*p-1] y))=Vb:=by
    dsimp[Vb];congr 1;funext i;exact actual_original_relative_value_residue hN hp hy.periodic.2 i.val
  rw[eA] at hVa hIa' hMatchA hP hEnvA
  rw[eB] at hVb hIb' hMatchB hP hEnvB
  let Cha':TrackedReturn d hd a ((N*p)*q):=(Nat.mul_assoc N p q).symm ▸ Cha
  let Chb':TrackedReturn d hd b ((N*p)*q):=(Nat.mul_assoc N p q).symm ▸ Chb
  have hCastA:littleFill Cha'.L=littleFill Cha.L:=actual_tracked_return_little_fill_period_cast (Nat.mul_assoc N p q).symm Cha
  have hCastB:littleFill Chb'.L=littleFill Chb.L:=actual_tracked_return_little_fill_period_cast (Nat.mul_assoc N p q).symm Chb
  have hbnd(i:Fin (p*q)):=actual_original_paired_stage_rank_bands (M:=p*q) hd hN E hE ha hb S hbCopy A B Cha' Chb'
    (by rw[hCastA];exact hCha.trans hOa) (by rw[hCastB];exact hChb.trans hOb)
    (by rwa[hCastA]) (by rwa[hCastB]) hU (show (0:ℝ)<1 by norm_num) i (by omega)
  choose Band Mate hm using hbnd
  exact ⟨hVa,hVb,hIa',hIb',hMatchA,hMatchB,hP,hEnvA,hEnvB,hAnchA,hAnchB,Band,Mate,
    fun i=>by simpa only[hCastA,hCastB] using hm i⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
