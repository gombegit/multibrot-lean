/- Exact complete original-to-fixed-model ray dictionary on the
actual selected fine palette. Physical markers are identified
with the model dividing centers by the simultaneous true child
petal incidences, not by independent angle normalization.
Reconstructed recovery source, pending kernel check. -/
module
public import GeneralMultibrot.ActualALRelativeFineComponents
public import GeneralMultibrot.ActualALRelativeStageMarkMatch
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.ActualGRStageZeroAnchors
public import GeneralMultibrot.ActualFineIslandMarkCensus

@[expose] public section
open GeneralMultibrot.ActualOldAttachmentTransport (inside outside)
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRStageZeroAnchors GeneralMultibrot.ActualALFixedTailModelTower
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALRelativeStageMarkMatch GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualALRelativeFlowerPairMaterial GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualFineIslandMarkCensus GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.DynamicalRays
noncomputable section
open GeneralMultibrot.ActualFixedPortraitTransitive (NextGap nextGap_shift)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

private theorem cast_child_stage_fill_eq {d p q q':ℕ}{hd:2≤d}{E:ExteriorData d}{c a:ℂ}
    (h:q=q')(S:Stage hd E a p q):
    stageZeroSurvivor (show Stage hd E a p q' from h ▸ S) c=stageZeroSurvivor S c:=by
  cases h
  rfl

private theorem cast_return_fill_eq {d r s:ℕ}{c:ℂ}(h:r=s)(L:MarkedReturnData d r c):
    littleFill ((h ▸ L:MarkedReturnData d s c).L)=littleFill L.L:=by
  cases h
  rfl

structure RelativePhysicalMarkGeometry where
  y:ℂ
  yExact:ExactPeriodicPoint d c y (towerPeriod base T.q (j+1)*towerPeriod 1 T'.relative (i+1))
  anchor:Fin (towerPeriod 1 T'.relative (i+1))→ℂ
  b_eq:∀k,anchor k=(criticalIter d c)^[ (M.packet.r k).val] y
  bMem:∀k,anchor k∈actualFlower M.packet.Child.L (M.packet.r k)
  model:∀k,A.support.J (anchor k)=(criticalIter d A.support.a)^[k.val] M.New.y
  portrait:∀k,(phases d hd c (anchor k)).ncard=T'.relative (i+1)
  companions:∀k:Fin (towerPeriod 1 T'.relative (i+1)),
    let K:=actualFlower M.packet.Child.L (M.packet.r k)
    ∀P∈landingAngles d hd c (anchor k),∃Q:ℝ,P<Q∧Q<P+1∧Q∈landingAngles d hd c (anchor k)∧
      anchor k∈closure (K∩inside hd c (anchor k) P Q)∧anchor k∈closure (K∩outside hd c (anchor k) P Q)
  match_all:∀(t:ℕ)(z:ℂ)(k:Fin (towerPeriod 1 T'.relative (i+1))),
    let K:=actualFlower M.packet.Child.L (M.packet.r k)
    let F:=((criticalIter d c)^[towerPeriod base T.q (j+1)*t])
    let I:=connectedComponentIn (F⁻¹'K) z
    let R:={v∈I|F v=anchor k}
    I⊆littleFill A.support.P.L→TrueGlobalMarkMatch hd c A.support.a A.support.J R (A.support.J '' R)

theorem actual_AL_relative_physical_mark_geometry
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d):
    Nonempty (RelativePhysicalMarkGeometry A M):=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let p:=towerPeriod 1 T'.relative (i+1)
  let q:=T'.relative (i+1)
  let l:ℕ:=(j+1)+(i+1)
  let l₀:ℕ:=(j+1)+i
  let f:=criticalIter d c
  let g:=criticalIter d A.support.a
  let J:=A.support.J
  have hn:0<n:=G.per.1
  have hp:0<p:=by have:=M.pPos;omega
  have hq:2≤q:=(T'.bound (i+1)).1
  have hNP:0<n*p:=Nat.mul_pos hn hp
  have hN:0<n*p*q:=Nat.mul_pos hNP (by omega)
  have hPeriod:towerPeriod base T.q l=n*p:=by
    dsimp [l,n,p]
    rw [M.relative,towerPeriod_factor,actual_tower_period_shift]
  have hQ:T.q l=q:=by simp [l,q,M.relative]
  let Ch:Stage hd E c (n*p) q:=hQ ▸ (hPeriod ▸ (T.stage l).S)
  obtain ⟨Child,hChild,x,hx,hxPer,α₀,β₀,hα₀,hβ₀,hNe₀,hAP₀,hAM₀⟩:=
    actual_stage_zero_return_divider hd E hE Ch
  have hChildEq:littleFill Child.L=sourceZero T l:=by
    rw [hChild]
    change stageZeroSurvivor (hQ ▸ (hPeriod ▸ (T.stage l).S):Stage hd E c (n*p) q) c=_
    rw [cast_child_stage_fill_eq,stage_cast_parent_survivor_eq]
    rfl
  have hOldEq:towerPeriod base T.q (l₀+1)=n*p:=by
    rw [show l₀+1=l by dsimp [l,l₀];omega]
    exact hPeriod
  obtain ⟨Lold,hU,hVc,hVb,hVf,hSkip,h0,hOldfill⟩:=
    actual_stage_zero_survivor_is_littleFill hd E hE (T.stage l₀).S (T.stage l₀).S.aInCopy (T.stage l₀).S.a_ne_root
  let Old₀:MarkedReturnData d (towerPeriod base T.q (l₀+1)) c:=⟨Lold,hU,hVc,hVb,hVf,hSkip,h0⟩
  let Old:MarkedReturnData d (n*p) c:=hOldEq ▸ Old₀
  have hOldfill':littleFill Old.L=sourceZero T l₀:=(cast_return_fill_eq hOldEq Old₀).trans hOldfill.symm
  have hOld:littleFill Old.L⊆littleFill A.support.P.L:=by
    rw [hOldfill',A.support.fill]
    exact actual_arbitrary_base_zero_nested hE T (by dsimp [l₀];omega)
  have hSub:littleFill Child.L⊆littleFill Old.L:=by
    rw [hChildEq,hOldfill']
    exact actual_arbitrary_base_zero_nested hE T (by dsimp [l,l₀];omega)
  let y:=f x
  have hy:ExactPeriodicPoint d c y (n*p):=exact_periodic_shift hxPer 1
  have hyK:y∈f '' littleFill Child.L:=mem_image_of_mem f hx
  have hxRel:x=f^[n*p-1] y:=by
    change x=f^[n*p-1] (f x)
    rw [←iterate_succ_apply,show (n*p-1).succ=n*p by omega]
    exact hxPer.periodic.2.symm
  let α:ℝ:=(d:ℝ)*α₀
  let β:ℝ:=(d:ℝ)*β₀
  have hα:α∈landingAngles d hd c y:=by simpa [α,y] using GeneralMultibrot.ActualPositivePhaseAttachment.actual_shifted_angle_lands (k:=1) hd hc.1 hα₀
  have hβ:β∈landingAngles d hd c y:=by simpa [β,y] using GeneralMultibrot.ActualPositivePhaseAttachment.actual_shifted_angle_lands (k:=1) hd hc.1 hβ₀
  have hμ:cycleMultiplier d c x (n*p)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hxPer.periodic)).ne')
  have hNe:phaseAngle α≠phaseAngle β:=by
    intro he
    apply hNe₀
    apply landing_power_injective hd (globalChart d hd) hc.1
      (periodic_orbit_nonzero_multiplier hd hxPer.periodic hμ 1) (norm_phaseAngle α₀) (norm_phaseAngle β₀) hα₀ hβ₀
    simpa only [α,β,phaseAngle_pow,pow_one] using he
  obtain ⟨hAP,hAM⟩:=actual_orbit_angle_exact_period hd hc.1 hxPer hμ hN hα₀ hAP₀ hAM₀ 1
    (show α∈landingAngles d hd c (orbitPoint d c x 1) from hα)
  let kOld:=M.packet.Child
  have hSame:littleFill Child.L=littleFill kOld.L:=by
    apply subset_antisymm ?_ ?_
    · intro z hz
      have hJ:J z∈littleFill (M.S (i+1)).P.L:=by
        rw [(M.S (i+1)).fill,M.fill (i+1),←hChildEq]
        exact mem_image_of_mem J hz
      obtain ⟨w,hw,he⟩:=M.packet.childFill.symm ▸ hJ
      exact J.injective he ▸ hw
    · intro z hz
      have hJ:J z∈littleFill (M.S (i+1)).P.L:=M.packet.childFill ▸ mem_image_of_mem J hz
      rw [(M.S (i+1)).fill,M.fill (i+1),←hChildEq] at hJ
      obtain ⟨w,hw,he⟩:=hJ
      exact J.injective he ▸ hw
  have hImg:J '' littleFill Child.L=littleFill (M.S (i+1)).P.L:=by rw [hSame,M.packet.childFill]
  let OC:ReturnGeom Old.L:=⟨Old.component,Old.connected,Old.bounded,Old.full,Old.skip,Old.zero⟩
  let NC:ReturnGeom Child.L:=⟨Child.component,Child.connected,Child.bounded,Child.full,Child.skip,Child.zero⟩
  let bphys:Fin p→ℂ:=fun k=>f^[ (M.packet.r k).val] y
  have hGeo(k:Fin p):=actual_relative_marked_children_geometry hd hq (M.packet.r k).isLt hc hy Old.L Child.L
    OC.Ueq OC.Vconn OC.Vbounded OC.zero NC.Ueq NC.Vconn NC.Vbounded NC.Vfull NC.skip NC.zero hSub hyK hα hAP hAM
  have hCore:littleFill Child.L⊆G.K 0:=by
    rw [hChildEq,G.baseCap,G.centerEq]
    have hZ:sourceZero T l⊆sourceZero T (j+1):=actual_arbitrary_base_zero_nested hE T (by dsimp [l];omega)
    have hB:sourceZero T (j+1)⊆sourceFlower T (j+1) 0:=by
      intro v hv
      exact mem_iUnion₂.mpr ⟨0,Finset.mem_range.mpr (by have:2≤T.q (j+1):=(T.stage (j+1)).S.q_ge;omega),v,hv,by simp⟩
    exact hZ.trans hB
  -- The residue indexing is retained from the chosen packet. Its
  -- explicit arithmetic is recovered from the literal flower-image
  -- construction, which must be exported independently of the witness.
  -- hIdx is supplied by the packet's exact residue field below.
  have hIdx(k:Fin p):(M.packet.r k).val+1=n*(k.val+1):=M.packet.r_formula k
  have hExp(k:Fin p)(z:Fin q):z.val*(n*p)+(M.packet.r k).val+1=n*(z.val*p+k.val+1):=by
    rw [show z.val*(n*p)+(M.packet.r k).val+1=z.val*(n*p)+((M.packet.r k).val+1) by omega,hIdx]
    ring
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  obtain ⟨hyM,hyKM⟩:=actual_next_state_anchor hd hq (M.Z (i+1)).per
    (M.S i).P.L (M.S (i+1)).P.L (M.Z i).cell M.New
  have hModelGeo(k:Fin p):=actual_relative_marked_children_geometry hd hq k.isLt A.support.ha hyM
    (M.S i).P.L (M.S (i+1)).P.L (M.S i).geom.Ueq (M.S i).geom.Vconn (M.S i).geom.Vbounded (M.S i).geom.zero
    (M.S (i+1)).geom.Ueq (M.S (i+1)).geom.Vconn (M.S (i+1)).geom.Vbounded
    (M.S (i+1)).geom.Vfull (M.S (i+1)).geom.skip (M.S (i+1)).geom.zero M.sub hyKM
    M.New.gap.1 M.New.phaseFixed M.New.phaseMinimal
  have hBoth(k:Fin p)(z:Fin q):J (bphys k)∈g^[z.val*p+k.val+1] '' littleFill (M.S (i+1)).P.L:=by
    have hB: bphys k∈ f^[z.val*(n*p)+(M.packet.r k).val+1] '' littleFill Child.L:=(hGeo k).1 z |>.2.1
    obtain ⟨u,hu,he⟩:=hB
    refine ⟨J u,hImg ▸ mem_image_of_mem J hu,?_⟩
    rw [←hConj 0 _ _ (hCore hu),←hExp,he]
  have hAlign:∀k,J (bphys k)=g^[k.val] M.New.y:=by
    intro k
    let z₀:Fin q:=⟨0,by omega⟩
    let z₁:Fin q:=⟨1,by omega⟩
    obtain ⟨L,R,hG,hI,hC,hSide⟩:=(hModelGeo k).2.1
    by_contra he
    have hMeet:(inside hd A.support.a (g^[k.val] M.New.y) (L z₀) (R z₀)∩
        inside hd A.support.a (g^[k.val] M.New.y) (L z₁) (R z₁)).Nonempty:=
      ⟨J (bphys k),hSide z₀ ⟨hBoth k z₀,he⟩,hSide z₁ ⟨hBoth k z₁,he⟩⟩
    have heq:=actual_shared_adjacent_gap_marks_equal hd A.support.ha.1 (hG z₀).1 (hG z₀).2
      (hG z₁).1 (hG z₁).2 hMeet
    exact (show z₀≠z₁ by simp [z₀,z₁]) (hI heq.1)
  have hCeq(k:Fin p):actualFlower Child.L (M.packet.r k)=actualFlower kOld.L (M.packet.r k):=by
    simp only [actualFlower,hSame]
    rfl
  have hBmem(k:Fin p):bphys k∈actualFlower kOld.L (M.packet.r k):=by
    rw [←hCeq]
    exact mem_iUnion.2 ⟨⟨0,by omega⟩,(hGeo k).1 _ |>.2.1⟩
  have hBcount(k:Fin p):(phases d hd c (bphys k)).ncard=q:=by
    rw [←Nat.card_coe_set_eq]
    exact actual_satellite_orbit_phase_count hd hq hc.1 hy (hc.2.1 _ _ hy.periodic) hα hβ hNe hAP hAM (M.packet.r k).val
  have hNext(k:Fin p)(P:ℝ)(hP:P∈landingAngles d hd c (bphys k)):
      ∃Q:ℝ,P<Q∧Q<P+1∧Q∈landingAngles d hd c (bphys k)∧
      bphys k∈closure (actualFlower kOld.L (M.packet.r k)∩inside hd c (bphys k) P Q)∧
      bphys k∈closure (actualFlower kOld.L (M.packet.r k)∩outside hd c (bphys k) P Q):=by
    obtain ⟨L,R,hG,hI,hC,hS⟩:=(hGeo k).2.1
    obtain ⟨z,hz⟩:=hC P hP
    obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hz
    have hShift:NextGap (landingAngles d hd c (bphys k)) P (R z+m):=by
      rw [hm]
      exact nextGap_shift (fun _ hv j=>landingAngles_add_int hv j) (hG z).1 m
    have hLt:R z+(m:ℝ)<P+1:=by rw [hm];linarith [(hG z).2]
    have hPair:=(actual_relative_flower_every_pair_material hd hq hc hy Old.L Child.L OC NC hSub hyK hα hAP hAM (M.packet.r k)).2
    obtain ⟨hIn,hOut⟩:=hPair P (R z+m) hShift.2.2.1 hLt hP hShift.2.1
    rw [hCeq] at hIn hOut
    exact ⟨_,hShift.2.2.1,hLt,hShift.2.1,hIn,hOut⟩
  refine ⟨⟨y,hy,bphys,fun _=>rfl,hBmem,hAlign,hBcount,hNext,?_⟩⟩
  intro t z k K F I R hI
  have hJb:(f^[n*(k.val+1)]) x=(f^[ (M.packet.r k).val]) y:=by
    rw [hxRel,←iterate_add_apply,show n*(k.val+1)+(n*p-1)=(M.packet.r k).val+n*p by
      have h:=hIdx k
      omega,iterate_add_apply]
    exact congrArg (f^[(M.packet.r k).val]) hy.periodic.2
  have hPG:littleFill A.support.P.L⊆filledJuliaSet d c:=fun v hv=>
    littleCycle_subset_filled hn A.support.P.L (mem_littleCycle.2 ⟨0,hn,v,hv,by simp⟩)
  have hI':connectedComponentIn (F⁻¹'actualFlower Child.L (M.packet.r k)) z⊆littleFill A.support.P.L:=by
    rw [hCeq];exact hI
  have hMatch:=actual_relative_stage_mark_match hd hn hp hq hc A.support.ha A.support.P Old Child hOld hSub
    hy hyK hα hβ hNe hAP hAM hxRel hx J A.support.conjugacy A.support.image hPG (k.val+1) (M.packet.r k) hJb t z hI'
  simpa only [hCeq] using hMatch

end GeneralMultibrot.ActualALMeasuredSelection
