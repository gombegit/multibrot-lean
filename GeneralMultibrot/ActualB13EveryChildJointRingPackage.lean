/- Choose the actual full-return target and source petal collars
and the *same* univalent forward image at every absolute phase.
All three based rings retain the old B8 axis. No independent
choice of a root sheet or physical marker is made. Unverified. -/
module
public import GeneralMultibrot.ActualB13JointPhaseRingPackage
public import GeneralMultibrot.ActualB13EveryAbsolutePhaseChildImage
public import GeneralMultibrot.ActualB13AbsolutePhaseJointCollar
public import GeneralMultibrot.ActualB13AbsolutePhaseChildImages
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDLInverseCollars
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

structure EveryChildJointRingPackage {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)) where
  H₀:PhasePetalHostData V n (zeroPhase T n)
  Hᵢ:PhasePetalHostData V n i
  collar:InverseCollar d (T.p (n+1)) c
    (phasePetal T n (zeroPhase T n) (zeroChild T n))
    (phasePetal T n (zeroPhase T n) (zeroChild T n))
    (phaseSafeHost T n (zeroPhase T n) (zeroChild T n))
    (phaseSafeHost T n (zeroPhase T n) (zeroChild T n))
  sourceComp:collar.U=connectedComponentIn (((criticalIter d c)^[T.p (n+1)])⁻¹'collar.V)
    ((T.cell (n+1)).y)
  shiftInj:InjOn ((criticalIter d c)^[(T.child n i j).val]) collar.U
  Wᵢ:Set ℂ
  shiftImage:Wᵢ=((criticalIter d c)^[(T.child n i j).val]) ''collar.U
  phaseComp:Wᵢ=connectedComponentIn (((criticalIter d c)^[T.p (n+1)-(T.child n i j).val])⁻¹'collar.V)
    (phaseDivider T n i)
  phaseSafe:Wᵢ⊆phaseSafeHost T n i j
  phasePetalSub:phasePetal T n i j⊆Wᵢ
  phaseOpen:IsOpen Wᵢ
  phaseSimply:IsSimplyConnected Wᵢ
  phaseBounded:IsBounded Wᵢ
  phaseExact:phasePetal T n i j=Wᵢ∩
    ((criticalIter d c)^[T.p (n+1)-(T.child n i j).val])⁻¹'phasePetal T n (zeroPhase T n) (zeroChild T n)
  sourceRing:PhaseRingOnCollar H₀ (zeroChild T n) collar.U
  targetRing:PhaseRingOnCollar H₀ (zeroChild T n) collar.V
  phaseRing:PhaseRingOnCollar Hᵢ j Wᵢ

theorem actual_every_child_joint_ring_package {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    Nonempty (EveryChildJointRingPackage V n i j):=by
  let i₀:=zeroPhase T n
  let j₀:=zeroChild T n
  obtain ⟨H₀⟩:=actual_phase_petal_host_data V n i₀
  obtain ⟨Hᵢ⟩:=actual_phase_petal_host_data V n i
  obtain ⟨ho₀,hQ₀⟩:=H₀.safe_open j₀
  obtain ⟨hoᵢ,hQᵢ⟩:=Hᵢ.safe_open j
  let k:ℕ:=(T.child n i j).val
  have hi:k < T.p (n+1):=(T.child n i j).isLt
  let F:=criticalIter d c
  let L:=T.L (n+1)
  let G:=T.G (n+1)
  let N:=T.cell (n+1)
  have hRet:=GeneralMultibrot.ActualLittlePhaseHomeomorph.actual_return_image_little_fill hd L G.Ueq G.Vconn G.Vbounded G.zero
  have hFillc:=GeneralMultibrot.ActualLittleConnected.actual_littleFill_connected hd (T.p_pos (n+1)) L G.Ueq G.Vbounded G.Vfull G.skip G.zero
  have hEq:phasePetal T n i₀ j₀=F ''littleFill L:=by simp[phasePetal,i₀,j₀,zeroPhase,zeroChild,L,F]
  have hEqᵢ:phasePetal T n i j=F^[k+1] ''littleFill L:=by rfl
  have hGeo:=H₀.petals j₀
  have ha:N.y∈F ''littleFill L:=by
    have H:=hGeo.2.2.2.2.2.1
    simpa[hEq,phaseDivider,i₀,zeroPhase,N] using H
  obtain ⟨hPer,_⟩:=actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n) (T.L n) L (T.cell n) N
  have hAnchor:F^[k] N.y=phaseDivider T n i:=by
    have hk:k=j.val*T.p n+i.val:=rfl
    rw[hk,Nat.mul_comm j.val (T.p n),Nat.add_comm,iterate_add_apply]
    exact congrArg (F^[i.val]) ((show IsPeriodicPt F (T.p n) N.y from hPer.periodic.2).mul_const j.val)
  obtain ⟨A,hA,hInj,hWo,hWs,hWb,hQW,hWS,hWc,hWe⟩:=
    actual_absolute_phase_joint_collar hd (T.p_pos (n+1)) hi L hRet hFillc.isPreconnected
      G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero ha N.returnFix
      (hEq ▸ hGeo.2.1) (hEq ▸ hGeo.2.2.1) (hEq ▸ hGeo.2.2.2.1) (hEq ▸ hGeo.2.2.2.2.1)
      ho₀ hoᵢ ho₀ (hEq ▸ hQ₀) (hEq ▸ hQ₀) (hEqᵢ ▸ hQᵢ)
  have hCast (X:Set ℂ) (he:X=F ''littleFill L) :
      ∃A':InverseCollar d (T.p (n+1)) c X X (phaseSafeHost T n i₀ j₀) (phaseSafeHost T n i₀ j₀),
        A'.U=A.U ∧ A'.V=A.V:=by
    subst X
    exact ⟨A,rfl,rfl⟩
  obtain ⟨A',hAU,hAV⟩:=hCast _ hEq
  let Wᵢ:=F^[k] ''A'.U
  have hA':A'.U=connectedComponentIn ((F^[T.p (n+1)])⁻¹'A'.V) N.y:=by simpa only[hAU,hAV,F] using hA
  have hInj':InjOn (F^[k]) A'.U:=by simpa only[hAU,hAV,F] using hInj
  have hWo':IsOpen Wᵢ:=by simpa only[Wᵢ,hAU,hAV] using hWo
  have hWs':IsSimplyConnected Wᵢ:=by simpa only[Wᵢ,hAU,hAV] using hWs
  have hWb':IsBounded Wᵢ:=by simpa only[Wᵢ,hAU,hAV] using hWb
  have hQW':phasePetal T n i j⊆Wᵢ:=by simpa only[Wᵢ,hAU,hAV,hEqᵢ] using hQW
  have hWS':Wᵢ⊆phaseSafeHost T n i j:=by simpa only[Wᵢ,hAU,hAV] using hWS
  have hWc':Wᵢ=connectedComponentIn ((F^[T.p (n+1)-(T.child n i j).val])⁻¹'A'.V) (phaseDivider T n i):=by
    rw[←hAnchor]
    simpa only[Wᵢ,hAU,hAV] using hWc
  have hWe':phasePetal T n i j=Wᵢ∩(F^[T.p (n+1)-(T.child n i j).val])⁻¹'phasePetal T n i₀ j₀:=by
    simpa only[Wᵢ,hAU,hAV,hEq,hEqᵢ] using hWe
  obtain ⟨M₀⟩:=actual_phase_ring_on_collar H₀ j₀ A'.openU A'.simplyU A'.boundedU A'.containsK A'.subU
  obtain ⟨Mₜ⟩:=actual_phase_ring_on_collar H₀ j₀ A'.openV A'.simplyV A'.boundedV A'.containsL A'.subV
  obtain ⟨Mᵢ⟩:=actual_phase_ring_on_collar Hᵢ j hWo' hWs' hWb' hQW' hWS'
  exact ⟨⟨H₀,Hᵢ,A',hA',hInj',Wᵢ,rfl,hWc',hWS',hQW',hWo',hWs',hWb',hWe',M₀,Mₜ,Mᵢ⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
