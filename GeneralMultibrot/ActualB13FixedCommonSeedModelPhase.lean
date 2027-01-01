/- Fix each real model E seed angle BEFORE any finite Q.
The common characteristic original phase and its actual
two hybrid phase limits determine the same normalized
circular phase by the true shared chart rotation theorem.
An arbitrary one real representative can be selected once;
all later finite comparisons retain that exact phase. -/
module
public import GeneralMultibrot.ActualB13GeneralSharedModelRayRotation
public import GeneralMultibrot.ActualB13FiniteDictionaryFromGlobalMatch
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000

theorem actual_fixed_common_seed_model_phase {d N:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {X Y L M:Set ℂ}{x y:ℂ}{A:ℝ}
    (hX:X⊆littleFill S.base.left.L)(hY:Y⊆littleFill S.base.right.L)
    (hx:x∈X)(hy:y∈Y)
    (hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hMatchA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X L)
    (hMatchB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y M):
    ∃B:ℝ,B∈landingAngles d hd C.Ca.a (C.Ca.J x)∧B∈landingAngles d hd C.Cb.a (C.Cb.J y)∧
      Tendsto (fun t=>globalPhi d hd C.Ca.a
        (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t))) (𝓝[>]0) (𝓝 (phaseAngle B))∧
      Tendsto (fun t=>globalPhi d hd C.Cb.a
        (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle A) t))) (𝓝[>]0) (𝓝 (phaseAngle B)):=by
  obtain ⟨⟨v,z⟩,hv,hz,hLimA⟩:=hMatchA.1 (phaseAngle A,x) ⟨norm_phaseAngle _,hx,hA⟩
  obtain ⟨⟨w,z'⟩,hw,hz',hLimB⟩:=hMatchB.1 (phaseAngle A,y) ⟨norm_phaseAngle _,hy,hB⟩
  have hLa:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a v) (𝓝[>]0) (𝓝 (C.Ca.J x)):=hz ▸ hv.2.2
  have hLb:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a w) (𝓝[>]0) (𝓝 (C.Cb.J y)):=hz' ▸ hw.2.2
  have hW:w=v:=by
    have h:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG
      (ω:=1) (fun j u hu=>by simpa using (hAligned j u hu).symm)
      (hX hx) (hY hy) (norm_phaseAngle A) hv.1 hw.1 hA hB hLimA hLimB hLa hLb
    simpa using h
  obtain ⟨B,hPhase⟩:=exists_real_angle hv.1
  refine ⟨B,?_,?_,?_,?_⟩
  · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a (phaseAngle B)) _ _
    rw[hPhase];exact hLa
  · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (phaseAngle B)) _ _
    rw[hPhase,←hW];exact hLb
  · rw[hPhase];exact hLimA
  · rw[hPhase,←hW];exact hLimB

end GeneralMultibrot.ActualNormalizedFilledEnd
