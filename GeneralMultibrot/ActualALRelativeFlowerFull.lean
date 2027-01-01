/-
Private general-degree Multibrot AL3.0. Whole relative periodic
flowers have genuine full compact connected geometry directly
from two nested actual little returns and their physical divider;
no old cell system, bounded-ray cutoff or presumed connectedness
of the union is needed. This makes the actual central intermediate
filled-disk model available before Phase A refinement.
-/
module
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import GeneralMultibrot.ActualGRPrefixPhaseAAlignment

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRPrefixPhaseAAlignment
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRawPhaseCapture
noncomputable section
namespace GeneralMultibrot.ActualALRelativeFlowerFull
set_option maxHeartbeats 2300000

theorem actual_relative_flower_full {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (hSub:littleFill Lnew⊆littleFill Lold)(hyK:y∈criticalIter d c '' littleFill Lnew)
    {A:ℝ}(ha:A∈landingAngles d hd c y)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    (i:Fin p):
    IsCompact (actualFlower Lnew i)∧IsPreconnected (actualFlower Lnew i)∧
      IsPreconnected (actualFlower Lnew i)ᶜ∧(actualFlower Lnew i).Nontrivial:=by
  let f:=criticalIter d c
  have hp:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  let b:ℂ:=f^[i.val] y
  let C:=fun j:ℕ=>f^[j*p+i.val+1] '' littleFill Lnew
  have hGeo:=actual_relative_marked_children_geometry hd hq i.isLt hc hy Lold Lnew
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hyK ha hPer hMin
  obtain ⟨A',B',hGap,hInj,hCov,hSide⟩:=hGeo.2.1
  have hUfull:IsPreconnected Lnew.Uᶜ:=by
    rw [G.Ueq];exact actual_return_source_full hd Lnew.Vopen G.Vbounded G.Vfull
  have hKFull:=littleFill_full_of_source_full hd Lnew hUfull
  have hKc:=actual_littleFill_connected hd hpq Lnew G.Ueq G.Vbounded G.Vfull G.skip G.zero
  have hCcompact:∀j<q,IsCompact (C j):=fun j hj=>(hGeo.1 ⟨j,hj⟩).2.2.1
  have hCfull:∀j<q,IsPreconnected (C j)ᶜ:=by
    intro j hj
    have hlt:j*p+i.val+1≤p*q:=by
      calc j*p+i.val+1≤(j+1)*p:=by rw [Nat.add_mul,one_mul];have hi:=i.isLt;omega
        _≤q*p:=Nat.mul_le_mul_right _ (by omega)
        _=p*q:=Nat.mul_comm _ _
    have hbC:b∈C j:=(hGeo.1 ⟨j,hj⟩).2.1
    have hEq:=little_phase_component hd Lnew hKc.isPreconnected hlt hbC
    change C j=connectedComponentIn ((f^[p*q-(j*p+i.val+1)]) ⁻¹' littleFill Lnew) b at hEq
    rw [hEq]
    refine compact_preimage_component_full (return_continuous d c _) (iterate_isOpenMap hd c _)
      (littleFill_isCompact Lnew) hKFull ?_
    rw [←hEq];exact (hCcompact j hj).isBounded
  have hTouch:∀j k,j<k→k<q→∀z∈C j∩C k,z=b:=by
    intro j k hjk hk z hz
    let j':Fin q:=⟨j,hjk.trans hk⟩
    let k':Fin q:=⟨k,hk⟩
    by_contra hNe
    have hzJ:=hSide j' ⟨hz.1,by simpa [b] using hNe⟩
    have hzK:=hSide k' ⟨hz.2,by simpa [b] using hNe⟩
    have h:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j').1 (hGap j').2 (hGap k').1 (hGap k').2 ⟨z,hzJ,hzK⟩
    exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hInj h.1))
  have hFull:=finite_marked_union_full C (fun _=>b) q hCcompact hCfull hTouch
  have he:actualFlower Lnew i=⋃j∈Finset.range q,C j:=by
    ext z;constructor
    · intro hz
      obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      exact mem_iUnion₂.2 ⟨j.val,Finset.mem_range.2 j.isLt,hj⟩
    · intro hz
      obtain ⟨j,hj,hz'⟩:=mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨⟨j,Finset.mem_range.1 hj⟩,hz'⟩
  have hC:IsPreconnected (actualFlower Lnew i):=
    isPreconnected_iUnion ⟨b,mem_iInter.2 fun j=>(hGeo.1 j).2.1⟩
      (fun j=>(hGeo.1 j).2.2.2.1)
  refine ⟨he.symm ▸ hFull.1,hC,he.symm ▸ hFull.2,?_⟩
  let j:Fin q:=⟨0,by omega⟩
  obtain ⟨z,hz⟩:=(hGeo.1 j).2.2.2.2
  exact ⟨b,mem_iUnion.2 ⟨j,(hGeo.1 j).2.1⟩,z,mem_iUnion.2 ⟨j,hz.1⟩,
    fun he=>hz.2 (mem_singleton_iff.2 he.symm)⟩

/-- Every actual central bouquet of the arbitrary-prefix physical
satellite tower, beyond its initial stage, has the full compact
connected nontrivial geometry needed by the sewn AL model.
The two actual returns and their divider are obtained from the
actual Stage narrow survivors, not supplied separately. -/
theorem actual_stage_central_flower_geometry {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(hE:∀c,E.chart c=parameterPhi d hd c)
    (hc:c∈RepellingInfinite d)(j:ℕ):
    IsCompact (sourceFlower T (j+1) 0)∧IsPreconnected (sourceFlower T (j+1) 0)∧
      IsPreconnected (sourceFlower T (j+1) 0)ᶜ∧(sourceFlower T (j+1) 0).Nontrivial:=by
  let p:=towerPeriod base T.q (j+1)
  let q:=T.q (j+1)
  let S₀:=(T.stage j).S
  let S₁:=(T.stage (j+1)).S
  obtain ⟨L₀,hU₀,hVc₀,hVb₀,hVf₀,hSkip₀,h0₀,hL₀⟩:=
    actual_stage_zero_survivor_is_littleFill hd E hE S₀ S₀.aInCopy S₀.a_ne_root
  obtain ⟨y,hy,hyR,hyA,hyB,_,L₁,hU₁,hVc₁,hVb₁,hVf₁,hSkip₁,h0₁,hyK,_,_,_,hEq,_,_⟩:=
    S₁.phase hE S₁.aInCopy S₁.a_ne_root
  have he₀:sourceZero T j=littleFill L₀:=hL₀
  have he₁:sourceZero T (j+1)=littleFill L₁:=by
    change stageZeroSurvivor S₁ c=littleFill L₁
    unfold stageZeroSurvivor stageValueSurvivor
    rw [←hEq]
    exact actual_first_phase_fill_full_preimage hd S₁.pos L₁ hU₁ h0₁
  have hSub:littleFill L₁⊆littleFill L₀:=by
    rw [←he₀,←he₁]
    exact (actual_arbitrary_base_zero_nested hE T) (by omega)
  let O:ReturnGeom L₀:=⟨hU₀,hVc₀,hVb₀,hVf₀,hSkip₀,h0₀⟩
  let G:ReturnGeom L₁:=⟨hU₁,hVc₁,hVb₁,hVf₁,hSkip₁,h0₁⟩
  let R:MarkedReturnData d (p*q) c:=⟨L₁,hU₁,hVc₁,hVb₁,hVf₁,hSkip₁,h0₁⟩
  obtain ⟨⟨i,hi,hI⟩,_⟩:=actual_prefix_PhaseA_reservoir_alignment hd T (j+1) R he₁.symm
  have hh:=actual_relative_flower_full hd S₁.q_ge hc hy L₀ L₁ O G hSub hyK hyA S₁.AP S₁.AM i
  change actualFlower L₁ i=sourceFlower T (j+1) 0 at hI
  rwa [hI] at hh

end GeneralMultibrot.ActualALRelativeFlowerFull
