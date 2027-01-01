/- Complete per-residue normalized old-divider portraits agree in
the fixed already aligned charts, BEFORE choosing Q. This is
derived from the true literal paired original periodic ray
families and both actual full global hybrid mark matches.
The assertion is pointwise at each actual corresponding orbit
vertex, not merely equality of the union of circular angles. -/
module
public import GeneralMultibrot.ActualB13FixedCommonSeedModelPhase
public import GeneralMultibrot.ActualB13OriginalRelativeOrbitPhaseFamily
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
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_paired_model_vertex_full_portrait {d N:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {X Y A B:Set ℂ}{x y:ℂ}
    (hX:X⊆littleFill S.base.left.L)(hY:Y⊆littleFill S.base.right.L)
    (hx:x∈X)(hy:y∈Y)(hAx:C.Ca.J x∈A)(hBy:C.Cb.J y∈B)
    (hMatchA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J X A)
    (hMatchB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y B)
    (hPortrait:actualLandedPhases d hd a x=actualLandedPhases d hd b y):
    actualLandedPhases d hd C.Ca.a (C.Ca.J x)=actualLandedPhases d hd C.Cb.a (C.Cb.J y):=by
  have hLabels:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Hb j u=(1:ℂ)*P.Ha j u:=by
    intro j u hu;simpa using (hAligned j u hu).symm
  apply subset_antisymm
  · intro u hu
    obtain ⟨⟨v,z⟩,hv,he,hLimA⟩:=hMatchA.2 (u,C.Ca.J x) ⟨hu.1,hAx,hu.2⟩
    have hz:z=x:=hJa.injective (by simpa using he.symm)
    subst z
    have hvB:v∈actualLandedPhases d hd b y:=hPortrait ▸ (show v∈actualLandedPhases d hd a x from ⟨hv.1,hv.2.2⟩)
    obtain ⟨⟨w,z'⟩,hw,he',hLimB⟩:=hMatchB.1 (v,y) ⟨hvB.1,hy,hvB.2⟩
    have hLandB:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a w) _ (𝓝 (C.Cb.J y)):=he' ▸ hw.2.2
    have eq:w=u:=by
      have q:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hLabels
        (hX hx) (hY hy) hv.1 hu.1 hw.1 hv.2.2 hvB.2 hLimA hLimB hu.2 hLandB
      simpa using q
    exact eq ▸ ⟨hw.1,hLandB⟩
  · intro u hu
    obtain ⟨⟨v,z⟩,hv,he,hLimB⟩:=hMatchB.2 (u,C.Cb.J y) ⟨hu.1,hBy,hu.2⟩
    have hz:z=y:=hJb.injective (by simpa using he.symm)
    subst z
    have hvA:v∈actualLandedPhases d hd a x:=hPortrait.symm ▸ (show v∈actualLandedPhases d hd b y from ⟨hv.1,hv.2.2⟩)
    obtain ⟨⟨w,z'⟩,hw,he',hLimA⟩:=hMatchA.1 (v,x) ⟨hvA.1,hx,hvA.2⟩
    have hLandA:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a w) _ (𝓝 (C.Ca.J x)):=he' ▸ hw.2.2
    have eq:u=w:=by
      have q:=actual_any_common_physical_ray_model_rotation hd ha hb C P hJa hJb hα hβ hInf hInG hLabels
        (hX hx) (hY hy) hv.1 hw.1 hu.1 hvA.2 hv.2.2 hLimA hLimB hLandA hu.2
      simpa using q
    exact eq.symm ▸ ⟨hw.1,hLandA⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
