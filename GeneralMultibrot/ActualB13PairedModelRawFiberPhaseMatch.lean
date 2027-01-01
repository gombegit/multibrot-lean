/- Genuine paired normalized rank rays from the SAME ORIGINAL
selected physical inverse fiber. The original Q moves only the
actual finite rank points and their true rays; the two fixed
hybrid charts transfer those finite rays. The common actual
degree-root rotation identifies their model circular phases,
including every nonperiodic intermediate rank. No compact
Julia-set transport under Q is assumed. -/
module
public import GeneralMultibrot.ActualB13GeneralSharedModelRayRotation
public import GeneralMultibrot.ActualB13FiniteDictionaryFromGlobalMatch
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_paired_model_raw_fiber_phase_match {d N:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (Q:ℂ≃ₜℂ){X Y L M:Set ℂ}
    (hX:X⊆littleFill S.base.left.L)(hY:Y⊆littleFill S.base.right.L)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X L)
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y M)
    (hQF:Q '' X=Y)
    (hRay:∀u∈Prod.fst '' actualRayLandingPairs hd a X,∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    ∀(v z:ℂ),(v,z)∈actualRayLandingPairs hd C.Ca.a L→
      ∃u x:ℂ,(u,x)∈actualRayLandingPairs hd a X∧(u,Q x)∈actualRayLandingPairs hd b Y∧
        C.Ca.J x=z∧(v,C.Cb.J (Q x))∈actualRayLandingPairs hd C.Cb.a M∧
        Tendsto (fun t=>globalPhi d hd C.Ca.a
          (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>]0) (𝓝 v)∧
        Tendsto (fun t=>globalPhi d hd C.Cb.a
          (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>]0) (𝓝 v):=by
  intro v z hz
  obtain ⟨⟨u,x⟩,hx,hEq,hLimA⟩:=hA.2 (v,z) hz
  have hxY:Q x∈Y:=hQF ▸ mem_image_of_mem Q hx.2.1
  have hQRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 (Q x)):=by
    refine (Q.continuous.continuousAt.tendsto.comp hx.2.2).congr' ?_
    filter_upwards[self_mem_nhdsWithin] with t ht
    exact hRay u (mem_image_of_mem Prod.fst hx) t ht
  have hxB:(u,Q x)∈actualRayLandingPairs hd b Y:=⟨hx.1,hxY,hQRay⟩
  obtain ⟨⟨w,z'⟩,hz',hEq',hLimB⟩:=hB.1 (u,Q x) hxB
  have hLabels:∀j θ,θ∈physicalFullPulledPhases S.base.left j C.x→P.Hb j θ=(1:ℂ)*P.Ha j θ:=by
    intro j θ hθ;simpa using (hAligned j θ hθ).symm
  have hPhase:w=v:=by
    have h:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hLabels
      (hX hx.2.1) (hY hxY) hx.1 hz.1 hz'.1 hx.2.2 hQRay hLimA hLimB
      (hEq ▸ hz.2.2) (hEq' ▸ hz'.2.2)
    simpa using h
  have hEqB : z'=C.Cb.J (Q x):=hEq'
  exact ⟨u,x,hx,hxB,hEq.symm,by simpa only[hPhase,hEqB] using hz',hLimA,hPhase ▸ hLimB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
