/- Complete actual primitive one-phase contact sew. The noncut beta
anchor has either a true multiple-ray fan or exactly one landed phase.
Both branches yield the same literal physical and canonical-germ
comparison on all actual low marked rays, and the genuine terminal
comparison on every punctured little-fill point near the contact. -/
module
public import GeneralMultibrot.ActualAKLSPrimitiveBetaPair
public import GeneralMultibrot.ActualAKLSActualBandFamily
public import GeneralMultibrot.ActualAKLSSingleContactFans
public import GeneralMultibrot.ActualAKLSSingleContactCanonicalSew

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualConnectedPieceGap
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualAKLSPairedContactFans GeneralMultibrot.ActualAKLSPairedContactFansRepelling
open GeneralMultibrot.ActualAKLSSingleContactFans GeneralMultibrot.ActualAKLSSingleContactCanonicalSew
open GeneralMultibrot.ActualAKLSSingleBandContactPatch GeneralMultibrot.ActualAKLSActualBandFamily
open GeneralMultibrot.ActualAKLSPrimitiveBetaPair GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard
namespace GeneralMultibrot.ActualAKLSPrimitiveContactSew
set_option maxHeartbeats 6500000

theorem actual_primitive_one_phase_contact_sew {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(B:CommonPrimitiveBeta C)
    {H₀:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (hH₀:NoWanderingDomains.IsQCAnalytic H₀ β₀)(hXY:H₀ B.x=B.y)
    (hImg:H₀ '' littleFill S.base.left.L=littleFill S.base.right.L)
    (hConj:∀ᶠ z in 𝓝 B.x,(criticalIter d b)^[n] (H₀ z)=H₀ ((criticalIter d a)^[n] z)):
    ∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧H B.x=B.y∧
      (∀θ∈landingAngles d hd a B.x,∃T:ℝ,∀t≤T,
        H (realRayTime d hd a (phaseAngle θ) n t)=realRayTime d hd b (phaseAngle θ) n t)∧
      (∀θ∈landingAngles d hd a B.x,∃T:ℝ,∀t≤T,
        H=ᶠ[𝓝 (realRayTime d hd a (phaseAngle θ) n t)]
          (fun z=>globalChi d hd b (globalPhi d hd a z)))∧
      ∃δ>0,∀z∈(littleFill S.base.left.L\{B.x})∩ball B.x δ,H=ᶠ[𝓝 z]H₀:=by
  classical
  have hn:=S.base.hn
  let K:=littleFill S.base.left.L
  let K':=littleFill S.base.right.L
  have hK:IsCompact K:=littleFill_isCompact _
  have hKa:K⊆filledJuliaSet d a:=tracked_fill_subset_global hn S.base.left
  have hKb:K'⊆filledJuliaSet d b:=tracked_fill_subset_global hn S.base.right
  have hFull':IsPreconnected K':=(actual_littleFill_connected hd hn S.base.right.L
    S.base.right.hU S.base.right.hVb S.base.right.hVf S.base.right.hSkip S.base.right.h0).isPreconnected
  have hInv:MapsTo ((criticalIter d a)^[n]) K K:=fun z hz=>littleFill_return_invariant _ hz
  by_cases hTwo:∃θ∈landingAngles d hd a B.x,phaseAngle θ≠phaseAngle B.A
  · obtain ⟨F⟩:=actual_paired_full_contact_fans_repellingInfinite hd hn ha hb B.hClass B.hA B.hAP hTwo
    obtain ⟨θ₂,hθ₂,hne⟩:=hTwo
    obtain ⟨A',B',hGap,hB1,hSector⟩:=actual_connected_piece_inside_adjacent_gap hd hn ha.1 B.hxP
      (ha.2.1 _ _ B.hxP.periodic) B.hA hθ₂ hne.symm B.hAP B.hNonA B.hNEA
      (sdiff_subset.trans hKa) (fun hz=>hz.2 rfl)
    obtain ⟨u,hu,v,hv,huv⟩:=C.hTwo
    have huB:u∈actualLandedPhases d hd b C.y:=C.hΘ ▸ hu
    let I:MarkedPhaseInput d hd a b B.x B.y n:=
      {K:=K,K':=K',H:=H₀,βH:=β₀,hK:=hK,hKa:=hKa,hKb:=hKb,hx:=B.hx,hy:=B.hy,
       hConn:=B.hNonA,hConn':=B.hNonB,hFull':=hFull',hInv:=hInv,hQC:=hH₀,
       hHy:=hXY,hHK:=hImg,hConj:=hConj,A:=A',B:=B',hGap:=hGap,hB1:=hB1,hSector:=hSector,
       z:=C.x,w:=C.y,hZ:=⟨C.hxK,B.hxNe.symm⟩,hW:=⟨C.hyK,B.hyNe.symm⟩,
       u:=u,hu:=hu.1,hMarkA:=hu.2,hMarkB:=huB.2}
    let P:Fin 1→MarkedPhaseInput d hd a b B.x B.y n:=fun _=>I
    obtain ⟨H,β,hQC,hX,hRay,hCanon,hMatch⟩:=actual_marked_phase_band_family hn ha.1 hb.1 F
      P (fun i j _=>Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega))
    have hIndex(θ:ℝ)(hθ:θ∈landingAngles d hd a B.x):
        ∃j<F.q,phaseAngle (F.Da.R j).angle=phaseAngle θ∧phaseAngle (F.Db.R j).angle=phaseAngle θ:=by
      obtain ⟨k,hk₀,hk₁⟩:=normalize_angle_interval B.A θ
      have hL:θ+(k:ℝ)∈landingAngles d hd a B.x:=landingAngles_add_int hθ k
      obtain ⟨j,hj,hjEq⟩:=F.hACover _ ⟨hL,hk₀,hk₁⟩
      have hEq:phaseAngle (F.Da.R j).angle=phaseAngle θ:=by rw [hjEq,phaseAngle_add_int]
      exact ⟨j,hj,hEq,(congrArg phaseAngle (F.hLabels j hj.le)).symm.trans hEq⟩
    refine ⟨H,β,hQC,hX,?_,?_,?_⟩
    · intro θ hθ
      obtain ⟨j,hj,hA,hB⟩:=hIndex θ hθ
      simpa only [hA,hB] using hRay j hj.le
    · intro θ hθ
      obtain ⟨j,hj,hA,hB⟩:=hIndex θ hθ
      simpa only [hA] using hCanon j hj.le
    · exact hMatch 0
  · have hOnly:∀θ∈landingAngles d hd a B.x,phaseAngle θ=phaseAngle B.A:=
      fun θ hθ=>not_not.mp (fun h=>hTwo ⟨θ,hθ,h⟩)
    obtain ⟨F,G,hLabels⟩:=actual_paired_single_complete_contact_fans hd hn ha hb B.hClass B.hA B.hAP hOnly
    let I:SingleBandInput F.D G.D:=
      {K:=K,K':=K',H:=H₀,βH:=β₀,hK:=hK,hKsub:=hKa,hK'sub:=hKb,hx:=B.hx,hy:=B.hy,
       hKc:=B.hNonA,hKn:=B.hNEA,hK'c:=hFull',hK'n:=B.hNEB,hInv:=hInv,
       hH:=hH₀,hHy:=hXY,hHK:=hImg,hConj:=hConj}
    obtain ⟨H,β,hQC,hX,hRay,hCanon,hMatch⟩:=actual_single_contact_quotient_sew_canonical F.D G.D
      hn ha.1 hb.1 F.hC G.hC F.β G.β F.hQC G.hQC F.hL G.hL F.hS G.hS hLabels I
    refine ⟨H,β,hQC,hX,?_,?_,hMatch⟩
    · intro θ hθ
      have he:phaseAngle θ=phaseAngle B.A:=hOnly θ hθ
      simpa only [F.h0,G.h0,he] using hRay 0 (by omega)
    · intro θ hθ
      have he:phaseAngle θ=phaseAngle B.A:=hOnly θ hθ
      simpa only [F.h0,he] using hCanon 0 (by omega)

end GeneralMultibrot.ActualAKLSPrimitiveContactSew
