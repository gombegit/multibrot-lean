/- Every actual primitive disjoint tracked return has one fixed
physical access, from the actual normalized model's noncut beta.
Its intrinsic limit is computed through the SAME selected hybrid
chart, allowing all regular preimage root lifts. No assumption
that this particular beta is globally dividing. -/
module
public import GeneralMultibrot.ActualAKLSPrimitiveBetaCore
public import GeneralMultibrot.ActualAKLSGlobalHybridChart
public import GeneralMultibrot.ActualPrimitiveRegularRootCoverage
public import GeneralMultibrot.ActualBetaNoncut
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.ActualAKLSPrimitiveBetaCore GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RationalRayLanding
namespace GeneralMultibrot.ActualPrimitiveFixedRootSeed
set_option maxHeartbeats 2600000

theorem actual_primitive_fixed_root_seed {d p:ℕ}(hd:2≤d)(hp:2≤p)
    {c:ℂ}(hc:c∈RepellingInfinite d)(T:TrackedReturn d hd c p)(C:ModelChart T)
    (hJ:IsHomeomorph C.J)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill T.L)
      ((criticalIter d c)^[j] ''littleFill T.L)):
    ∃x∈littleFill T.L,∃u v:ℂ,‖u‖=1∧‖v‖=1∧u^(d^p)=u∧v^d=v∧
      Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c u) (𝓝[>]0) (𝓝 x)∧
      Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) C.a v) (𝓝[>]0) (𝓝 (C.J x))∧
      Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun q=>globalChi d hd q.1 q.2) c u t)))
        (𝓝[>]0) (𝓝 v):=by
  have hp0:0<p:=by omega
  have hPer:(phaseAngle (0:ℝ))^(d^1)=phaseAngle 0:=by simp[phaseAngle]
  obtain ⟨β,hβF,hβJ,hβL⟩:=periodic_ray_lands hd (globalChart d hd) C.ha.1
    (norm_phaseAngle 0) one_pos hPer
  have hβK:β∈filledJuliaSet d C.a:=(isClosed_filledJuliaSet hd _).frontier_subset hβJ
  obtain ⟨x,hx,hxJ⟩:=(C.Img.symm ▸ hβK : β∈C.J ''littleFill T.L)
  let f:=criticalIter d c
  have hxFix:IsPeriodicPt f p x:=by
    apply hJ.injective
    rw[C.Conj _ (C.KV hx),hxJ]
    simpa only[iterate_one] using hβF
  let m:=minimalPeriod f x
  have hm0:0<m:=hxFix.minimalPeriod_pos hp0
  have hmle:m≤p:=hxFix.minimalPeriod_le hp0
  have hmFix:f^[m] x=x:=isPeriodicPt_minimalPeriod f x
  have hxP:ExactPeriodicPoint d c x p:=by
    refine ⟨hp0,le_antisymm hmle ?_⟩
    by_contra! hm
    have h0:x∈f^[0] ''littleFill T.L:=by simpa using hx
    exact disjoint_left.1 (hDis 0 hp0 m hm hm0.ne) h0 ⟨x,hx,hmFix⟩
  have hNon:IsPreconnected (littleFill T.L\{x}):=by
    let E:=hJ.homeomorph C.J
    apply E.isEmbedding.isInducing.isPreconnected_image.mp
    change IsPreconnected (C.J ''(littleFill T.L\{x}))
    rw[image_diff hJ.injective,image_singleton,C.Img,hxJ]
    exact (actual_angle_zero_noncut hd C.ha.1 hβL).isPreconnected
  have hxNe:x≠0:=by
    intro he
    have hμ:cycleMultiplier d c x p=0:=(cycleMultiplier_eq_zero_iff hd c x p).2
      ⟨0,hp0,by simpa using he⟩
    have hR:=hc.2.1 x p hxP.periodic
    rw[hμ,norm_zero] at hR
    linarith
  have hNE:(littleFill T.L\{x}).Nonempty:=⟨0,T.h0,by simpa using hxNe.symm⟩
  have hK:=(actual_little_fill_geometry hd hp0 T.L T.hU T.hVb T.hVf T.hSkip T.h0).2.1
  obtain ⟨u,hu,huP,huL⟩:=actual_physical_fixed_return_access_of_noncut hd hc hxP
    (tracked_fill_subset_global hp0 T) (fun _ hz=>littleFill_return_invariant T.L hz) hK hx hNon hNE
  obtain ⟨v,hv,hvP,hvLim,hvL⟩:=hybrid_periodic_ray_transfer (m:=1) hd hp0 one_pos
    hc.1 C.ha.1 T.L C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hx hu huP huL
  exact ⟨x,hx,u,v,hu,hv,by simpa only[Nat.mul_one] using huP,by simpa only[pow_one] using hvP,huL,hvL,hvLim⟩

end GeneralMultibrot.ActualPrimitiveFixedRootSeed
