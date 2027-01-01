/- Literal consecutive satellite little returns give all petal and
child continuum data for physical one-bush axes. The anchor is
the actual dividing point and the child flowers exclude it. -/
module
public import GeneralMultibrot.ActualPhaseAPetalReturnImages
public import GeneralMultibrot.ActualALPeriodicPetalMaps
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualALPeriodicPetalMaps
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_phase_one_bush_physical_data {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y v:ℂ}(hc:c∈RepellingInfinite d)
    (hy:ExactPeriodicPoint d c y p)(hv:ExactPeriodicPoint d c v (p*q))
    {H:ℝ}(hH:0<H){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(N:LittleReturn d c ((p*q)*r))
    (gL:ReturnGeom L)(gM:ReturnGeom M)(gN:ReturnGeom N)
    (A:CellSystem hd c H L X)
    (B:CellSystem hd c H M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (C:CellSystem hd c H N ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
      range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] v)))
    (hML:littleFill M⊆littleFill L)(hNM:littleFill N⊆littleFill M)(i:Fin p):
    let f:=criticalIter d c
    let Q:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill M
    let T:=fun j:Fin q=>actualFlower N (childPhase i j)
    let a:=f^[i.val] B.y
    let K:=actualFlower M i
    (∀j,T j⊆Q j ∧ Q j⊆K ∧ a∈Q j ∧ a∉T j)∧
    (∀j,IsCompact (T j)∧IsPreconnected (T j)∧IsPreconnected (T j)ᶜ∧(T j).Nontrivial)∧
    (∀j,IsCompact (Q j)∧IsPreconnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial)∧
    (∀j k,j≠k→Disjoint (Q j) (T k))∧
    (∀j,f^[p] '' Q j=Q (childSuccessor hq j))∧
    (∀j,f^[p] '' T j=T (childSuccessor hq j))∧f^[p] a=a∧
    (∀j,Q j=connectedComponentIn (f^[p]⁻¹'Q (childSuccessor hq j)) a) :=by
  intro f Q T a K
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨hPer,hY⟩:=actual_next_state_anchor hd hq hy L M A B
  have hGeo:=actual_relative_marked_children_geometry hd hq i.isLt hc hPer L M
    gL.Ueq gL.Vconn gL.Vbounded gL.zero gM.Ueq gM.Vconn gM.Vbounded gM.Vfull gM.skip gM.zero hML
    hY B.gap.1 B.phaseFixed B.phaseMinimal
  obtain ⟨hQgeo,⟨U,V,hGap,hInj,hCov,hSide⟩,_⟩:=hGeo
  have hChild:=actual_state_next_flowers hd hr hc hv hH M N gM gN B C hNM
  have hFull:=actual_state_next_flower_full hd hr hc hv M N gM gN B C hNM
  have hTQ(j:Fin q):T j⊆Q j:=(hChild (childPhase i j)).2.2.2.1
  have haQ:∀j,a∈Q j:=fun j=>(hQgeo j).2.1
  have haX:a∈X∪range (fun i:Fin p=>f^[i.val] y):=by
    have e:a∈(X∪range (fun i:Fin p=>f^[i.val] y))∩Q ⟨0,by omega⟩:=by
      change a∈(X∪range (fun i:Fin p=>f^[i.val] y))∩f^[(0:ℕ)*p+i.val+1] '' littleFill M
      rw[zero_mul,zero_add]
      let k:Fin (p*q):=childPhase i ⟨0,by omega⟩
      have hk:k.val=i.val:=by simp[k,childPhase]
      have h:=B.contact k
      rw[hk] at h
      rw[h]
      exact rfl
    exact e.1
  have haOff(j:Fin q):a∉T j:=fun hj=>disjoint_left.1 (hChild (childPhase i j)).2.2.2.2.1 hj haX
  have hT(j:Fin q):IsCompact (T j)∧IsPreconnected (T j)∧IsPreconnected (T j)ᶜ∧(T j).Nontrivial:=
    ⟨(hChild (childPhase i j)).1,(hChild (childPhase i j)).2.1,hFull (childPhase i j)⟩
  have hMod(j:Fin q): Q j=f^[(j.val*p+i.val+1)%(p*q)] '' littleFill M:=
    actual_little_phase_image_mod hd M gM.Ueq gM.Vconn gM.Vbounded gM.zero _
  have hQ(j:Fin q):IsCompact (Q j)∧IsPreconnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial:=by
    rw[hMod j]
    exact actual_little_petal_all_geometry hd hpq (Nat.mod_lt _ hpq) M gM
  have hQdis:∀j k,j≠k→Disjoint (Q j) (T k):=by
    intro j k hjk
    refine disjoint_left.2 ?_
    intro z hz ht
    have hza:z≠a:=fun he=>haOff k (he ▸ ht)
    have e:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j).1 (hGap j).2 (hGap k).1 (hGap k).2
      ⟨z,hSide j ⟨hz,hza⟩,hSide k ⟨hTQ k ht,hza⟩⟩
    exact hjk (hInj e.1)
  have hMret:=actual_return_image_little_fill hd M gM.Ueq gM.Vconn gM.Vbounded gM.zero
  have hNret:=actual_return_image_little_fill hd N gN.Ueq gN.Vconn gN.Vbounded gN.zero
  have hMc:=(actual_little_fill_geometry hd hpq M gM.Ueq gM.Vbounded gM.Vfull gM.skip gM.zero).2.1
  refine ⟨fun j=>⟨hTQ j,fun z hz=>mem_iUnion.2 ⟨j,hz⟩,haQ j,haOff j⟩,hT,hQ,hQdis,
    fun j=>actual_phase_petal_return_image hq M hMret i j,
    fun j=>actual_phase_child_return_image hq (by omega) N hNret i j,?_,
    fun j=>actual_phase_petal_return_component hd hq M hMc hMret i j a (haQ j)⟩
  change f^[p] (f^[i.val] B.y)=f^[i.val] B.y
  rw[←iterate_add_apply,Nat.add_comm p,iterate_add_apply]
  exact congrArg (f^[i.val]) hPer.periodic.2

end GeneralMultibrot.ActualNormalizedFilledEnd
