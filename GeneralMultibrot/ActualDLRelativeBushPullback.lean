/-
The whole normalized next-level bush pulls back to the literal
cycle of q actual child phases at offsets p*i inside the old zero
phase. All physical attaching marks remain actual preperiodic
vertices of the true child's ray portrait.
-/
module
public import GeneralMultibrot.ActualDLPhysicalFatComponents
public import GeneralMultibrot.ActualDLLittleCycleAttachments
public import GeneralMultibrot.ActualDLFiniteMarkedUnion
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLLittleCycleAttachments GeneralMultibrot.ActualDLFiniteMarkedUnion
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLRelativeBushPullback
set_option maxHeartbeats 1800000

/-- Exact whole relative bush inside the original actual old phase.
The selected q separate physical petal images are the full inverse
global chart image, not a connected subset assumed by tuning. -/
theorem actual_zero_relative_bush {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    {c a y:ℂ}(hc:c∈multibrotSet d)
    (P:MarkedReturnData d p c)(C:MarkedReturnData d (p*q) c)
    (hSub:littleFill C.L⊆littleFill P.L)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    (L:LittleReturn d a q)(hChildImg:J ''littleFill C.L=littleFill L)
    {A B:ℝ}(G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill C.L))
    (hPer:ExactPeriodicPoint d c y p)(hMu:cycleMultiplier d c y p≠0)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hModel:let E:=⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L
      IsCompact E∧IsConnected E∧IsPreconnected Eᶜ):
    let Q:=⋃i:Fin q,(criticalIter d c)^[p*i.val] ''littleFill C.L
    let E:=⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill L
    Q⊆littleFill P.L∧J ''Q=E∧IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧
      Q⊆filledJuliaSet d c∧AttachedMarked hd c y Q:=by
  let f:=criticalIter d c
  let F:=f^[p]
  let g:=criticalIter d a
  let K:=littleFill P.L
  let Kc:=littleFill C.L
  let E:=⋃i:Fin q,g^[i.val] ''littleFill L
  let Q:=⋃i:Fin q,f^[p*i.val] ''Kc
  have hq0:0<q:=by omega
  have hInv:MapsTo F K K:=fun _ hz=>littleFill_return_invariant P.L hz
  have hJIter(k:ℕ)(z:ℂ)(hz:z∈K):J (f^[p*k] z)=g^[k] (J z):=by
    rw[iterate_mul]
    induction k with
    | zero=>rfl
    | succ k ih=>change J (F^[k+1] z)=g^[k+1] (J z);rw[iterate_succ_apply',iterate_succ_apply',hConj _ (littleFill_subset_U P.L ((hInv.iterate k) hz)),ih]
  have hQK:Q⊆K:=by
    intro z hz
    obtain ⟨i,⟨w,hw,rfl⟩⟩:=mem_iUnion.1 hz
    rw[iterate_mul];exact (hInv.iterate i.val) (hSub hw)
  have hJQ:J ''Q=E:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨i,⟨v,hv,rfl⟩⟩:=mem_iUnion.1 hw
      refine mem_iUnion.2 ⟨i,J v,hChildImg ▸ mem_image_of_mem _ hv,?_⟩
      exact (hJIter _ _ (hSub hv)).symm
    · intro hz
      obtain ⟨i,⟨v,hv,rfl⟩⟩:=mem_iUnion.1 hz
      obtain ⟨w,hw,hwe⟩:=hChildImg.symm ▸ hv
      refine ⟨f^[p*i.val] w,mem_iUnion.2 ⟨i,w,hw,rfl⟩,?_⟩
      rw[hJIter _ _ (hSub hw),hwe]
  have hQEq:Q=J.symm ''E:=by
    rw[←hJQ];ext z;constructor
    · intro hz;exact ⟨J z,mem_image_of_mem _ hz,J.symm_apply_apply z⟩
    · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩;simpa only[J.symm_apply_apply] using hv
  obtain ⟨hEc,hEp,hEf⟩:=hModel
  have hQC:IsCompact Q:=by rw[hQEq];exact hEc.image J.symm.continuous
  have hQp:IsConnected Q:=by rw[hQEq];exact hEp.image J.symm J.symm.continuous.continuousOn
  have hQf:IsPreconnected Qᶜ:=by
    rw[hQEq,show (J.symm ''E)ᶜ=J.symm ''Eᶜ from (J.symm.image_compl E).symm]
    exact hEf.image J.symm J.symm.continuous.continuousOn
  obtain ⟨hGeo,hNC⟩:=actual_little_cycle_attach_and_noncut hc C.L C.component C.connected C.bounded C.full C.skip C.zero G hPer hMu hAP
  let I:Fin q→Fin (p*q):=fun i=>⟨p*i.val,Nat.mul_lt_mul_of_pos_left i.isLt hp⟩
  have hI:Injective I:=fun i j h=>Fin.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Fin.val h))
  let Z:Fin q→Set ℂ:=fun i=>f^[p*i.val] ''Kc
  have hZ(i:Fin q):Z i=f^[(I i).val] ''Kc:=rfl
  have hZGeo(i:Fin q):IsCompact (Z i)∧IsConnected (Z i)∧IsPreconnected (Z i)ᶜ∧(Z i).Nontrivial∧
      Z i⊆filledJuliaSet d c∧AttachedMarked hd c y (Z i):=(hGeo (I i)).1 |> fun hc=>⟨hc,(hGeo (I i)).2.1,(hGeo (I i)).2.2.1,(hGeo (I i)).2.2.2.1,(hGeo (I i)).2.2.2.2.1,(hGeo (I i)).2.2.2.2.2.1⟩
  have hQG:Q⊆filledJuliaSet d c:=by intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact (hZGeo i).2.2.2.2.1 hi
  let i0:Fin q:=⟨0,hq0⟩
  have hQn:Q.Nontrivial:=(hZGeo i0).2.2.2.1.mono (subset_iUnion Z i0)
  letI:Nonempty (Fin q):=⟨i0⟩
  have hQA:AttachedMarked hd c y Q:=actual_finite_petal_union_attached_marked hc Z
    (fun i=>(hZGeo i).1) (fun i=>(hZGeo i).2.1.isPreconnected) (fun i=>(hZGeo i).2.2.2.2.1)
    (fun i=>actual_refine_marked_adjacent hd G.pos hc hPer hMu G.gap.1 hAP (hZGeo i).2.2.2.2.2)
    hQp.isPreconnected (fun i j hij z hz=>hNC (I i) (I j) (fun h=>hij (hI h)) z hz)
  exact ⟨hQK,hJQ,hQC,hQp,hQf,hQn,hQG,hQA⟩

end GeneralMultibrot.ActualDLRelativeBushPullback
