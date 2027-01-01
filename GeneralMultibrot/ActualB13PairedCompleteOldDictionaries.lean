/- ONE original physical phase dictionary simultaneously
realizes BOTH complete finite normalized old-star graphs.
Choose an original antecedent per left model phase; its SAME
original ray on the other side is known by the original paired
ray family. The actual shared-chart angular rigidity gives the
same model phase, and ORIGINAL rational lamination transports
the co-landing stars. The reverse global correspondence exhausts
the entire right model graph. No normalized fiber premise. -/
module
public import GeneralMultibrot.ActualB13FiniteDictionaryFromGlobalMatch
public import GeneralMultibrot.ActualB13GeneralSharedModelRayRotation
public import GeneralMultibrot.ActualB13OriginalCompletePhaseMatch
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualEventualPhaseForbidden
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4300000

theorem actual_paired_complete_old_dictionaries {d n m q:ℕ}(hd:2≤d)(hq:0<q)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {X Y L M:Set ℂ}
    (hX:X⊆littleFill S.base.left.L)(hY:Y⊆littleFill S.base.right.L)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X L)
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y M)
    (hOrig:Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y)
    (hEvent:Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d m q)
    (hTwo:∀u∈actualRayLandingPairs hd C.Ca.a L,∃v∈actualRayLandingPairs hd C.Ca.a L,
      u.1≠v.1∧u.2=v.2):
    let I:=actualRayLandingPairs hd C.Ca.a L
    ∃A:TrueFiniteRelativeMarks S.base.left C.Ca I,
    ∃B:TrueFiniteRelativeMarks S.base.right C.Cb I,
      A.phase=B.phase∧A.qa=B.qa∧
      (∀i,A.za i∈X∧B.za i∈Y)∧
      range A.qa=Prod.fst '' actualRayLandingPairs hd C.Ca.a L∧
      range B.qa=Prod.fst '' actualRayLandingPairs hd C.Cb.a M:=by
  classical
  intro I
  obtain ⟨A,hAX,hAqa,hAL,hAphase⟩:=actual_finite_relative_dictionary_of_global_match
    S.base.left C.Ca hX hA hTwo
  have hOrigPair(i:I):(A.phase i,A.za i)∈actualRayLandingPairs hd a X:=
    ⟨A.unit i,hAX i,A.zaLand i⟩
  have hChoose(i:I):∃z∈Y,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (A.phase i)) (𝓝[>]0) (𝓝 z):=by
    have h:A.phase i∈Prod.fst '' actualRayLandingPairs hd b Y:=
      hOrig ▸ mem_image_of_mem Prod.fst (hOrigPair i)
    obtain ⟨⟨u,z⟩,hz,he⟩:=h
    exact ⟨z,hz.2.1,he ▸ hz.2.2⟩
  choose z hz hLand using hChoose
  have hPairB(i:I):(A.phase i,z i)∈actualRayLandingPairs hd b Y:=⟨A.unit i,hz i,hLand i⟩
  have hChooseB(i:I):∃u∈actualRayLandingPairs hd C.Cb.a M,u.2=C.Cb.J (z i)∧
      Tendsto (fun t=>globalPhi d hd C.Cb.a (C.Cb.J
        (rayPt (fun p=>globalChi d hd p.1 p.2) b (A.phase i) t))) (𝓝[>]0) (𝓝 u.1):=hB.1 _ (hPairB i)
  choose u hu huEq huLim using hChooseB
  have hAligned' :∀j v,v∈physicalFullPulledPhases S.base.left j C.x→P.Hb j v=(1:ℂ)*P.Ha j v:=by
    intro j v hv;simpa using (hAligned j v hv).symm
  have hPhase(i:I):(u i).1=A.qa i:=by
    have h:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hAligned'
      (A.zaK i) (hY (hz i)) (A.unit i) (A.qaUnit i) (hu i).1
      (A.zaLand i) (hLand i) (A.qaLim i) (huLim i) (A.qaLand i) (huEq i ▸ (hu i).2.2)
    simpa using h
  have hEventA(i:I):A.phase i∈eventualPhaseSet d m q:=hEvent (mem_image_of_mem Prod.fst (hOrigPair i))
  have hPair(i j:I)(h:A.za i=A.za j):z i=z j:=by
    obtain ⟨w,hw,hw'⟩:=(actual_eventual_lamination_of_indistinguishable hd hq (hEventA i) (hEventA j)
      ha hb hCut).1 ⟨A.za i,A.zaLand i,h.symm ▸ A.zaLand j⟩
    exact (tendsto_nhds_unique (hLand i) hw).trans (tendsto_nhds_unique hw' (hLand j))
  let B:TrueFiniteRelativeMarks S.base.right C.Cb I:=
    {phase:=A.phase
     za:=z
     qa:=A.qa
     unit:=A.unit
     qaUnit:=A.qaUnit
     phaseInj:=A.phaseInj
     qaInj:=A.qaInj
     zaK:=fun i=>hY (hz i)
     zaLand:=hLand
     qaLand:=fun i=>hPhase i ▸ (huEq i ▸ (hu i).2.2)
     qaLim:=fun i=>hPhase i ▸ huLim i
     two:=fun i=>by obtain ⟨j,hji,hj⟩:=A.two i;exact ⟨j,hji,hPair j i hj⟩}
  refine ⟨A,B,rfl,rfl,fun i=>⟨hAX i,hz i⟩,hAL,?_⟩
  apply subset_antisymm
  · rintro v ⟨i,rfl⟩
    exact ⟨u i,hu i,hPhase i⟩
  · rintro v ⟨⟨v,z'⟩,hv,rfl⟩
    obtain ⟨⟨w,y'⟩,hw,he,hWB⟩:=hB.2 (v,z') hv
    have hwOrig:w∈Prod.fst '' actualRayLandingPairs hd a X:=hOrig.symm ▸ mem_image_of_mem Prod.fst hw
    obtain ⟨⟨w',x'⟩,hw',hW⟩:=hwOrig
    have hEq:w'=w:=hW
    subst w'
    obtain ⟨⟨v',x''⟩,hv',he',hWA⟩:=hA.1 (w,x') hw'
    have hPh:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hAligned'
      (hX hw'.2.1) (hY hw.2.1) hw'.1 hv'.1 hv.1 hw'.2.2 hw.2.2 hWA hWB
      (he' ▸ hv'.2.2) (he ▸ hv.2.2)
    have hPh':v=v':=by simpa using hPh
    have hMem:v'∈range A.qa:=hAL.symm ▸ mem_image_of_mem Prod.fst hv'
    rw[hPh']
    exact hMem

end GeneralMultibrot.ActualNormalizedFilledEnd
