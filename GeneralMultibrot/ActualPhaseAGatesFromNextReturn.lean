/-
Private general-degree Multibrot. End-to-end AL6.5 old-gate preservation
from the actual recursively constructed CellSystem and next genuine
satellite return. All no-bypass and bush avoidance premises are
discharged by true normalized inverse sectors and actual phase fills.
-/
module
public import GeneralMultibrot.ActualPhaseAPartialSource
public import GeneralMultibrot.ActualPhaseABushNoBypass

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAPartialSource GeneralMultibrot.ActualPhaseABushNoBypass
open GeneralMultibrot.ActualALGatePersistence GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualRayStripPullback
noncomputable section
namespace GeneralMultibrot.ActualPhaseAGatesFromNextReturn
set_option maxHeartbeats 3000000

/-- The actual partial component of every old host has a complete
inverse-old gate inside EACH old host gate, once the genuine next
satellite child provides the actual bush. No abstract old-star or
attachment/no-bypass data are assumed in addition to the already
constructed inductive CellSystem. -/
theorem actual_state_all_partial_gates {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c a b:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c b p)
    {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q)) (Lc:LittleReturn d a q)
    (O:ReturnGeom Lold) (N:ReturnGeom Lnew) (S:CellSystem hd c H Lold X)
    (hSub:littleFill Lnew⊆littleFill Lold) (hb:b∈littleFill Lnew)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) Lold J V0) (hChildImg:J '' littleFill Lnew=littleFill Lc)
    {θ θ':ℝ} (hθ:θ∈landingAngles d hd c b) (hθ':θ'∈landingAngles d hd c b)
    (hNe:phaseAngle θ≠phaseAngle θ')
    (hθP:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hθM:∀k:ℕ,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→p*q≤k) :
    ∀i:Fin p,∀g:↥(gatePairs hd c X (cell d hd c X H (S.sample i)) H),
      ∃P Q:ℝ,g.1.1≤P∧Q≤g.1.2∧Q<P+1∧
        NextGap {s:ℝ|(d:ℝ)^(p-i.val)*s∈oldAngles hd c X} P Q∧
        physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^(p-i.val))×ˢIoo P Q)⊆S.W i := by
  classical
  intro i g
  let f:=criticalIter d c
  let K:=f^[i.val+1] '' littleFill Lold
  let β:=f^[i.val] S.y
  let C:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill Lnew
  let Bush:=⋃j,C j
  let jcrit:Fin q:=⟨q-1,by omega⟩
  have hp:=hPer.1
  have hRep:=hc.2.1 _ _ hPer.periodic
  have hβK:β∈K:=by
    have e:(S.marks i).x (S.reserved i)∈range (S.marks i).x:=mem_range_self _
    rw [S.fullFiber i,S.reserve i] at e
    exact e.1
  have hβFix:f^[p] β=β:=by
    change f^[p] (f^[i.val] S.y)=f^[i.val] S.y
    rw [←iterate_add_apply,Nat.add_comm,iterate_add_apply,S.returnFix]
  obtain ⟨k,hk,A,B,hAB,hB1,hA,hB,hAP,hBP,hAM,hy,hcS,hAvoid,hRaw⟩:=
    actual_repelling_infinite_satellite_raw_strips hd hq hc hPer hRep Lnew
      N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hb hθ hθ' hNe hθP hθM
  let y:=orbitPoint d c b k
  have hyPer:ExactPeriodicPoint d c y p:=exact_periodic_shift hPer k
  have hNeβ:β≠f^[i.val] y:=by
    intro he
    have hOld:ExactPeriodicPoint d c β S.oldPeriod:=exact_periodic_shift S.per i.val
    have hNew:ExactPeriodicPoint d c (f^[i.val] y) p:=exact_periodic_shift hyPer i.val
    exact (Nat.ne_of_lt S.smaller) (hOld.2.symm.trans (he.symm ▸ hNew.2))
  have hRaw'(t:ℕ)(ht:t<q*p):
      ∃ M:MarkedStrip hd c (q*p-t) y A B H (f^[t+1] '' littleFill Lnew) (rawSource hd c y A B H (q*p) t),
        ∃ r:Fin d,M.x r=f^[t] y:=by
    have ht':t<p*q:=by simpa only [Nat.mul_comm q p] using ht
    have h:=hRaw H hH t ht'
    rw [Nat.mul_comm q p];exact h
  have hMul:p≤q*p:=by simpa using Nat.mul_le_mul_right p (show 1≤q by omega)
  have hCritIdx:(q-1)*p+i.val<q*p:=by
    calc (q-1)*p+i.val<((q-1)+1)*p:=by rw [Nat.add_mul,one_mul];have e:=i.isLt;omega
      _=q*p:=by rw [show q-1+1=q by omega]
  obtain ⟨M0,r0,hR0⟩:=hRaw' i.val (i.isLt.trans_le hMul)
  obtain ⟨M1,r1,hR1⟩:=hRaw' ((q-1)*p+i.val) hCritIdx
  have hLast:=hRaw' (p-1) ((show p-1<p by omega).trans_le hMul)
  rw [show p-1+1=p by omega] at hLast
  obtain ⟨Mlast,rlast,hRlast⟩:=hLast
  have hAttach:=actual_phaseA_relative_attachment hd hq i.isLt hc hyPer Lold Lnew Lc O N hSub hy T hChildImg
    hβK hβFix hNeβ hA hB hAP hBP hAM M0 M1 Mlast hR0 hRlast
  have hGeo:=actual_relative_marked_children_geometry hd hq i.isLt hc hyPer Lold Lnew O.Ueq O.Vconn O.Vbounded O.zero
    N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hSub hy hA hAP hAM
  have hBush:Bush⊆K:=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    exact (hGeo.1 j).1 hj
  have hBushCrit:f^[(q-1)*p+i.val+1] '' littleFill Lnew⊆Bush:=fun z hz=>mem_iUnion.2 ⟨jcrit,hz⟩
  have hAvoidOld(r:Fin d):(S.marks i).x r∉Bush:=by
    have e:(S.marks i).x r∈range (S.marks i).x:=mem_range_self _
    rw [S.fullFiber i] at e
    intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    exact hAttach.2.2.1 _ e.2 j hj
  have hNB:=actual_phaseA_relative_bush_no_bypass hd hq i.isLt hc hyPer Lold Lnew Lc O N hSub hy T hChildImg
    hβK hβFix hNeβ hA hB hAP hBP hAM M0 M1 Mlast hR0 hRlast (S.marks i) (S.cellMark i) (S.fullFiber i) hBushCrit
  have hSource:=actual_state_marked_partial_source hd hc hH Lold O S
  have hOldRep(x:ℂ)(hx:x∈X):∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖:=by
    obtain ⟨n,hn,hp'⟩:=S.oldPeriods x hx
    exact ⟨n,hp',hc.2.1 _ _ hp'.periodic⟩
  have hW:S.W i=connectedComponentIn ((f^[S.m i]) ⁻¹' sectorBelow hd c S.A S.B H S.y) (f^[i.val+1] 0):=by
    rw [S.WExact i,S.mExact i];rfl
  have hKne:K.Nonempty:=⟨f^[i.val+1] 0,mem_image_of_mem _ O.zero⟩
  have e:=actual_AL_every_old_gate_contains_partial_gate hd hc.1 hH S.oldFinite hOldRep (S.sampleFree i)
    hSource.1 S.gapWidth S.gap.1 S.gap.2.1 (S.marks i) hW (hSource.2 i) hKne hBush hAvoidOld hNB g
  rw [S.mExact i] at e
  exact e

end GeneralMultibrot.ActualPhaseAGatesFromNextReturn
