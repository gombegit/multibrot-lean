/- A pair of independently chosen local normalized straightening outputs
has a literal common OPEN comparison collar around the physical filled set.
The target parameter is independent of the choice of local chart. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
public import GeneralMultibrot.ActualPrimitiveNormalizedGlobalExternalMark
public import GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPrimitiveNormalizedHybridComparisonUnique
open GeneralMultibrot.ActualPrimitiveNormalizedGlobalExternalMark
open GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
open GeneralMultibrot.ActualPrimitiveAllCopyReturns
namespace GeneralMultibrot.ActualPrimitiveNormalizedLocalGlobalUniqueness
set_option maxHeartbeats 3500000

/-- The globalized conjugacies agree with the given local chart on an
open neighborhood. Intersect the two neighborhoods with their own
preimages under the SAME actual return. This proves true local
conjugacy on a common open neighborhood, not just on K. -/
theorem actual_two_local_globalized_normalized_models_equal {d:ℕ}(hd:2≤d)
    {K:Set ℂ}{F:ℂ→ℂ}(hF:Continuous F)(hFK:MapsTo F K K)
    {m:ℂ}(h0:(0:ℂ)∈K)(hm:m∈K)(hm0:m≠0)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {J1 J2:ℂ→ℂ}{V1 V2 U1 U2:Set ℂ}
    (hV1:IsOpen V1)(hV2:IsOpen V2)(hKV1:K⊆V1)(hKV2:K⊆V2)
    (hJ10:J1 0=0)(hJ20:J2 0=0)
    (hC1:∀z∈V1,J1 (F z)=criticalIter d a (J1 z))
    (hC2:∀z∈V2,J2 (F z)=criticalIter d b (J2 z))
    (hIm1:J1 ''K=filledJuliaSet d a)(hIm2:J2 ''K=filledJuliaSet d b)
    (hAe1:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J1 z)
    (hAe2:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ J2 z)
    {G1 G2:ℂ≃ₜℂ}{β1 β2:BeltramiCoeff}
    (hG1:IsQCAnalytic G1 β1)(hG2:IsQCAnalytic G2 β2)
    (hU1:IsOpen U1)(hU2:IsOpen U2)(hKU1:K⊆U1)(hKU2:K⊆U2)
    (hEq1:EqOn G1 J1 U1)(hEq2:EqOn G2 J2 U2)
    (hMark1:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a 1) (𝓝[>]0) (𝓝 (J1 m)))
    (hMark2:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b 1) (𝓝[>]0) (𝓝 (J2 m))):
    a=b∧EqOn J1 J2 K:=by
  let O:=((V1∩V2)∩(U1∩U2))∩F⁻¹' (U1∩U2)
  have hO:IsOpen O:=((hV1.inter hV2).inter (hU1.inter hU2)).inter ((hU1.inter hU2).preimage hF)
  have hKO:K⊆O:=fun z hz=>⟨⟨⟨hKV1 hz,hKV2 hz⟩,⟨hKU1 hz,hKU2 hz⟩⟩,⟨hKU1 (hFK hz),hKU2 (hFK hz)⟩⟩
  have hGC1:∀z∈O,G1 (F z)=criticalIter d a (G1 z):=by
    intro z hz
    rw[hEq1 hz.2.1,hEq1 hz.1.2.1,hC1 z hz.1.1.1]
  have hGC2:∀z∈O,G2 (F z)=criticalIter d b (G2 z):=by
    intro z hz
    rw[hEq2 hz.2.2,hEq2 hz.1.2.2,hC2 z hz.1.1.2]
  have hGAe1:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G1 z:=by
    filter_upwards[hAe1] with z hz hzK
    exact (hz hzK).congr_of_eventuallyEq (Filter.eventually_of_mem (hU1.mem_nhds (hKU1 hzK)) hEq1)
  have hGAe2:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ G2 z:=by
    filter_upwards[hAe2] with z hz hzK
    exact (hz hzK).congr_of_eventuallyEq (Filter.eventually_of_mem (hU2.mem_nhds (hKU2 hzK)) hEq2)
  have hGIm1:G1 ''K=filledJuliaSet d a:=
    ((hEq1.mono hKU1).image_eq).trans hIm1
  have hGIm2:G2 ''K=filledJuliaSet d b:=
    ((hEq2.mono hKU2).image_eq).trans hIm2
  have hGMark1:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a 1) (𝓝[>]0) (𝓝 (G1 m)):=by
    rwa[hEq1 (hKU1 hm)]
  have hGMark2:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b 1) (𝓝[>]0) (𝓝 (G2 m)):=by
    rwa[hEq2 (hKU2 hm)]
  obtain ⟨hab,hEq⟩:=actual_two_globalized_normalized_hybrid_models_equal hd ha hb h0 hm hm0 hG1 hG2
    ((hEq1 (hKU1 h0)).trans hJ10) ((hEq2 (hKU2 h0)).trans hJ20) hGIm1 hGIm2 hO hKO hGC1 hGC2 hGAe1 hGAe2 hGMark1 hGMark2
  exact ⟨hab,fun z hz=>(hEq1 (hKU1 hz)).symm.trans ((hEq hz).trans (hEq2 (hKU2 hz)))⟩

end GeneralMultibrot.ActualPrimitiveNormalizedLocalGlobalUniqueness
