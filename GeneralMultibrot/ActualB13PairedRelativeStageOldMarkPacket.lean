/- ACTUAL simultaneous relative old-mark packet for one genuine
paired satellite step. The two physical original source
families use the same literal N(i+1)-1 residues and the true
common characteristic ray. Each genuine model CellSystem orbit
is identified by the same original fixed prefix chart and exact
child fill, and the complete global ray match is retained. This
packet, rather than arbitrary model ray correspondence, feeds
the finite accumulated old-star dictionary. -/
module
public import GeneralMultibrot.ActualB13RelativeStageExactModelOldMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualGRStageSemicontinuity (stageZeroSurvivor)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000

theorem actual_paired_relative_stage_old_mark_packet {d N p q:ℕ}(hd:2≤d)
    (hN:0<N)(hp:0<p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)
    (hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    (Oa:TrackedReturn d hd a (N*p))(Ob:TrackedReturn d hd b (N*p))
    (Cha:TrackedReturn d hd a (N*(p*q)))(Chb:TrackedReturn d hd b (N*(p*q)))
    (hOa:littleFill Oa.L⊆littleFill A.L)(hOb:littleFill Ob.L⊆littleFill B.L)
    (hCha:littleFill Cha.L⊆littleFill Oa.L)(hChb:littleFill Chb.L⊆littleFill Ob.L)
    (hx:ExactPeriodicPoint d a x (N*p))(hy:ExactPeriodicPoint d b y (N*p))
    (hxK:x∈criticalIter d a '' littleFill Cha.L)(hyK:y∈criticalIter d b '' littleFill Chb.L)
    {U V:ℝ}(hUA:U∈landingAngles d hd a x)(hVA:V∈landingAngles d hd a x)
    (hUB:U∈landingAngles d hd b y)(hVB:V∈landingAngles d hd b y)
    (hNe:phaseAngle U≠phaseAngle V)(hPer:(phaseAngle U)^(d^((N*p)*q))=phaseAngle U)
    (hMin:∀k:ℕ,0<k→(phaseAngle U)^(d^k)=phaseAngle U→(N*p)*q≤k)
    (Sa:Stage hd E Ca.a p q)(Sb:Stage hd E Cb.a p q)
    (La:LittleReturn d Ca.a (p*q))(Lb:LittleReturn d Cb.a (p*q))
    (hFa:littleFill La=stageZeroSurvivor Sa Ca.a)(hFb:littleFill Lb=stageZeroSurvivor Sb Cb.a)
    (hIa:Ca.J '' littleFill Cha.L=littleFill La)(hIb:Cb.J '' littleFill Chb.L=littleFill Lb)
    {Ha Hb:ℝ}{Xa Xb:Set ℂ}(Ga:CellSystem hd Ca.a Ha La Xa)(Gb:CellSystem hd Cb.a Hb Lb Xb):
    let fa:=criticalIter d a
    let fb:=criticalIter d b
    let ga:=criticalIter d Ca.a
    let gb:=criticalIter d Cb.a
    let Va:=range (fun i:Fin p=>fa^[N*(i.val+1)] (fa^[N*p-1] x))
    let Vb:=range (fun i:Fin p=>fb^[N*(i.val+1)] (fb^[N*p-1] y))
    let Ma:=range (fun i:Fin p=>ga^[i.val] Ga.y)
    let Mb:=range (fun i:Fin p=>gb^[i.val] Gb.y)
    Va⊆littleFill A.L∧Vb⊆littleFill B.L∧
    Ca.J '' Va=Ma∧Cb.J '' Vb=Mb∧
    TrueGlobalMarkMatch hd a Ca.a Ca.J Va Ma∧TrueGlobalMarkMatch hd b Cb.a Cb.J Vb Mb∧
    Prod.fst '' actualRayLandingPairs hd a Va=Prod.fst '' actualRayLandingPairs hd b Vb∧
    Prod.fst '' actualRayLandingPairs hd a Va⊆eventualPhaseSet d 0 ((N*p)*q)∧
    Prod.fst '' actualRayLandingPairs hd b Vb⊆eventualPhaseSet d 0 ((N*p)*q)∧
    (∀i:Fin p,Ca.J (fa^[N*(i.val+1)-1] x)=ga^[i.val] Ga.y)∧
    ∀i:Fin p,Cb.J (fb^[N*(i.val+1)-1] y)=gb^[i.val] Gb.y:=by
  intro fa fb ga gb Va Vb Ma Mb
  obtain ⟨hVa,hMa,hMatchA,hRa⟩:=actual_relative_stage_exact_model_old_marks hd hN hp hq E hE ha
    A Ca Ja hJa Oa Cha hOa hCha hx hxK hUA hVA hNe hPer hMin Sa La hFa hIa Ga
  obtain ⟨hVb,hMb,hMatchB,hRb⟩:=actual_relative_stage_exact_model_old_marks hd hN hp hq E hE hb
    B Cb Jb hJb Ob Chb hOb hChb hy hyK hUB hVB hNe hPer hMin Sb Lb hFb hIb Gb
  obtain ⟨hOrig,hEnvA,hEnvB⟩:=actual_original_paired_relative_stage_phase_family hd hN hp (show 0<q by omega)
    ha hb hCut hx hy (norm_phaseAngle U) hPer hUA hUB
  exact ⟨hVa,hVb,hMa,hMb,hMatchA,hMatchB,hOrig,hEnvA,hEnvB,hRa,hRb⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
