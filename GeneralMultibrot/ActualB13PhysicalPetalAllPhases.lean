/- Generalized physical petal geometry, arbitrary absolute phase. Unverified. -/
/- Genuine physical Q_j and T_j data in the old value host, from
three actual CellSystems. All compact full holes, base points, and
the precise marked coordinates come from those same returns. -/
module
public import GeneralMultibrot.ActualPhysicalBandNormalizedHost
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualPhaseAValuePhysicalPetals
public import GeneralMultibrot.ActualSharedChildGapMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleCycleFullness GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.ActualSharedChildGapMark
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000

theorem actual_PhaseA_all_phase_physical_petals {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
    (Lnext:LittleReturn d c ((p*q)*r))
    (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lmid⊆littleFill Lold)
    {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
        range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
    (hSubNext:littleFill Lnext⊆littleFill Lmid)(i₀:Fin p):
    let f:=criticalIter d c
    let a:=f^[i₀.val] N.y
    let Ω:=cell d hd c X 1 (St.sample i₀)
    let K:=actualFlower Lmid i₀
    let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    K⊆Ω∧(∀j,Q j⊆K∧IsCompact (Q j)∧IsPreconnected (Q j)∧IsPreconnected (Q j)ᶜ∧
      (Q j).Nontrivial∧a∈Q j\T j)∧
    (∀j,T j⊆Q j∧IsCompact (T j)∧IsPreconnected (T j)∧IsPreconnected (T j)ᶜ∧
      (T j).Nontrivial)∧Pairwise (Disjoint on T)∧
    (∀j k:Fin q,j≠k→Disjoint (Q j) (T k)):=by
  intro f a Ω K Q T
  let X':Set ℂ:=X∪range (fun i:Fin p=>f^[i.val] y)
  have hpq:0<p*q:=Nat.mul_pos hy.1 (by omega)
  obtain ⟨hAper,hAY⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  have hGeom:=actual_relative_marked_children_geometry hd hq i₀.isLt hc hAper Lold Lmid
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hAY
    N.gap.1 N.phaseFixed N.phaseMinimal
  have hParent:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub i₀
  have hChild:=actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hChildFull:=actual_state_next_flower_full hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext
  have hi:i₀.val < p*q:=i₀.isLt.trans_le (Nat.le_mul_of_pos_right p (by omega))
  have hAin:a∈X':=by
    let z:Fin (p*q):=⟨i₀.val,hi⟩
    have h:a∈X'∩(f^[z.val+1] '' littleFill Lmid):=by
      rw[N.contact z]
      simp[a,z,f]
    exact h.1
  have hUfull:IsPreconnected Lmid.Uᶜ:=by
    rw[G.Ueq];exact actual_return_source_full hd Lmid.Vopen G.Vbounded G.Vfull
  have hFillFull:=littleFill_full_of_source_full hd Lmid hUfull
  have hFillC:=actual_littleFill_connected hd hpq Lmid G.Ueq G.Vbounded G.Vfull G.skip G.zero
  have hRet:f^[p*q] '' littleFill Lmid=littleFill Lmid:=actual_return_image_little_fill hd Lmid G.Ueq G.Vconn G.Vbounded G.zero
  refine ⟨hParent.2.2.2.2.2.2,?_,?_,?_,?_⟩
  · intro j
    have hQ:Q j⊆K:=fun _ hz=>mem_iUnion.2 ⟨j,hz⟩
    have hG:=hGeom.1 j
    have hF:=actual_arbitrary_phase_compact_full hd hpq Lmid (littleFill_isCompact Lmid)
      hFillC.isPreconnected hFillFull G.zero hRet (j.val*p+i₀.val+1)
    obtain ⟨z,hz⟩:=hG.2.2.2.2
    refine ⟨hQ,hG.2.2.1,hG.2.2.2.1,hF.2.2,⟨a,hG.2.1,z,hz.1,fun h=>hz.2 h.symm⟩,
      hG.2.1,?_⟩
    exact fun hn=>disjoint_left.1 (hChild (childPhase i₀ j)).2.2.2.2.1 hn hAin
  · intro j
    exact ⟨(hChild (childPhase i₀ j)).2.2.2.1,(hChild (childPhase i₀ j)).1,
      (hChild (childPhase i₀ j)).2.1,(hChildFull (childPhase i₀ j)).1,(hChildFull (childPhase i₀ j)).2⟩
  · intro j k hjk
    exact (N.disjoint (fun h=>hjk ((childPhase_injective i₀) h))).mono
      (hChild (childPhase i₀ j)).2.2.2.2.2.2 (hChild (childPhase i₀ k)).2.2.2.2.2.2

  · obtain ⟨U,V,hGap,hInj,hCov,hSide⟩:=hGeom.2.1
    intro j k hjk
    refine disjoint_left.2 ?_
    intro z hzQ hzT
    have hzA:z≠a:=fun he=>disjoint_left.1 (hChild (childPhase i₀ k)).2.2.2.2.1 hzT (he.symm ▸ hAin)
    have hTK:T k⊆Q k:=(hChild (childPhase i₀ k)).2.2.2.1
    have hEq:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j).1 (hGap j).2
      (hGap k).1 (hGap k).2 ⟨z,hSide j ⟨hzQ,hzA⟩,hSide k ⟨hTK hzT,hzA⟩⟩
    exact hjk (hInj hEq.1)

end GeneralMultibrot.ActualNormalizedFilledEnd
