/- Physical value-residue geometry for arbitrary d. A sheet whose
literal forward return lies in the closed characteristic angular
sector occupies its actual old host, and every differently marked
fine child can be removed with a genuine landed ray. -/
module
public import GeneralMultibrot.ActualPhysicalSectorReservoirTransport
public import GeneralMultibrot.ActualPhaseAOuterAngleFamily
public import GeneralMultibrot.ActualPhaseAPetalReturnImages
public import GeneralMultibrot.ActualMarkedCycleContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualSharedChildGapMark
open GeneralMultibrot.ActualSatelliteTwoSidedChild GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_phase_A_petal_iterate_maps {d p q:ℕ}(hq:2≤q){c:ℂ}
    (L:LittleReturn d c (p*q))
    (hRet:(criticalIter d c)^[p*q] '' littleFill L=littleFill L)
    (i:Fin p)(j:Fin q)(n:ℕ):
    let f:=criticalIter d c
    let Q:=fun j:Fin q=>f^[j.val*p+i.val+1] '' littleFill L
    MapsTo (f^[p*n]) (Q j) (Q ((childSuccessor hq)^[n] j)):=by
  intro f Q
  have hOne:∀j:Fin q,MapsTo (f^[p]) (Q j) (Q (childSuccessor hq j)):=by
    intro j
    have e:f^[p] '' Q j=Q (childSuccessor hq j):=actual_phase_petal_return_image hq L hRet i j
    rw[←e]
    exact mapsTo_image _ _
  rw[iterate_mul]
  induction n with
  | zero=>simp only[iterate_zero,id_eq];exact mapsTo_id _
  | succ n ih=>
    rw[iterate_succ_apply',iterate_succ']
    exact (hOne _).comp ih

theorem actual_phase_A_value_sector_reservoir {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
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
    (hSubNext:littleFill Lnext⊆littleFill Lmid):
    let f:=criticalIter d c
    let a:=N.y
    let i₀:Fin p:=⟨0,hy.1⟩
    let j₀:Fin q:=⟨0,by omega⟩
    let Ω:=cell d hd c X 1 (St.sample i₀)
    let Q:=fun j:Fin q=>f^[j.val*p+i₀.val+1] '' littleFill Lmid
    let T:=fun j:Fin q=>actualFlower Lnext (childPhase i₀ j)
    ∀j:Fin q,∀n:ℕ,((childSuccessor hq)^[n]) j=j₀→
    ∀{R:Set ℂ},IsPreconnected R→(∀z∈R,0<greenPotential d c z∧greenPotential d c z<1)→
    (MapsTo (f^[p*n]) R (inside hd c a N.A N.B∪cut hd c a N.A N.B))→
    ∀b∈Q j,b∈closure R→
    ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧Q j⊆W∧R⊆W∧W⊆Ω∧
      (∀k≠j,Disjoint W (T k)):=by
  intro f a i₀ j₀ Ω Q T j n hn R hR hHeight hPush b hb hbC
  let X':Set ℂ:=X∪range (fun i:Fin p=>f^[i.val] y)
  obtain ⟨hAper,hAY⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
  have hpq:0<p*q:=Nat.mul_pos hy.1 (by omega)
  have hpqr:0<(p*q)*r:=Nat.mul_pos hpq (by omega)
  have hParent:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub i₀
  have hChild:=actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hGeom:=actual_relative_marked_children_geometry hd hq i₀.isLt hc hAper Lold Lmid
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hAY
    N.gap.1 N.phaseFixed N.phaseMinimal
  have hA0:f^[i₀.val] N.y=a:=by simp[i₀,a,f]
  rw[hA0] at hGeom
  obtain ⟨L,R',hGap,hInj,hCov,hSide⟩:=hGeom.2.1
  have hQΩ(k:Fin q):Q k⊆Ω:=fun _ hz=>hParent.2.2.2.2.2.2 (mem_iUnion.2 ⟨k,hz⟩)
  have hTa(k:Fin q):T k⊆Q k:=(hChild (childPhase i₀ k)).2.2.2.1
  have hAin:a∈X':=by
    have e:a∈X'∩(f^[((⟨0,hpq⟩:Fin (p*q)).val)+1] '' littleFill Lmid):=by
      change a∈(X∪range (fun i:Fin p=>f^[i.val] y))∩(f^[((⟨0,hpq⟩:Fin (p*q)).val)+1] '' littleFill Lmid)
      rw[N.contact ⟨0,hpq⟩]
      simp[a,f]
    exact e.1
  have hAN:a∉X:=by
    intro h
    exact disjoint_left.1 hParent.2.2.2.2.1 (by rw[←hA0];exact hParent.2.2.1) h
  have hTNe(k:Fin q):a∉T k:=fun h=>disjoint_left.1 (hChild (childPhase i₀ k)).2.2.2.2.1 h hAin
  have hQG(k:Fin q):Q k⊆filledJuliaSet d c:=by
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩:=littleCycle_residue hpq Lmid hw (k.val*p+i₀.val+1)
    exact littleCycle_subset_filled hpq Lmid (mem_littleCycle.2 ⟨_,Nat.mod_lt _ hpq,v,hv,he⟩)
  have hD(k:Fin q)(hk:k≠j):Disjoint (Q j) (T k):=by
    refine disjoint_left.2 ?_
    intro z hzJ hzT
    have hzNe:z≠a:=fun h=>hTNe k (h ▸ hzT)
    have hJ:=hSide j ⟨hzJ,hzNe⟩
    have hK:=hSide k ⟨hTa k hzT,hzNe⟩
    have hEq:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j).1 (hGap j).2
      (hGap k).1 (hGap k).2 ⟨z,hJ,hK⟩
    exact hk ((hInj hEq.1).symm)
  have hcQ:c∈Q j₀:=by
    refine ⟨0,G.zero,?_⟩
    simp[j₀,i₀,f,criticalIter,zero_pow (by omega:0<d).ne']
  have hcNe:c≠a:=by
    have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hAper.1
      (by simpa only[orbitPoint,iterate_zero,id_eq] using hAper.periodic.2)
    have hC:criticalOrbit d c 1=c:=by
      change (0:ℂ)^d+c=c
      rw[zero_pow (by omega:0<d).ne',zero_add]
    rw[←hC];exact hNo 1
  have hEq:inside hd c a (L j₀) (R' j₀)=inside hd c a N.A N.B:=
    actual_shared_adjacent_gap_sectors_equal hd hc.1 (hGap j₀).1 (hGap j₀).2 N.gap N.gapWidth
      ⟨c,hSide j₀ ⟨hcQ,hcNe⟩,N.valueIn⟩
  have hOutside(k:Fin q)(hk:k≠j₀):Q k\{a}⊆outside hd c a N.A N.B:=by
    have hMark:=actual_shared_adjacent_gap_marks_equal hd hc.1 (hGap j₀).1 (hGap j₀).2 N.gap N.gapWidth
      ⟨c,hSide j₀ ⟨hcQ,hcNe⟩,N.valueIn⟩
    have hNe:phaseAngle N.A≠phaseAngle (L k):=fun h=>hk ((hInj (hMark.1.trans h)).symm)
    exact (hSide k).trans (other_adjacent_gap_in_opposite_side hd hc.1 N.gap N.gapWidth
      (hGap k).1 (hGap k).2 hNe)
  have hOldSub:oldCuts d hd c X⊆oldCuts d hd c X':=by
    intro z hz
    obtain ⟨x,hx,hz⟩:=mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨x,Or.inl hx,hz⟩
  have hOld:=actual_old_cuts_exclude_distinct_sector_boundary hd hc.1 hAN N.gap.1 N.gap.2.1
    (N.exclude.mono_left hOldSub)
  have hRO:=actual_forward_sector_sheet_in_old_host hd hc.1 St.oldMap hOld hPush hR
    (fun z hz=>(hHeight z hz).2) (St.jordan i₀).isOpen (hQΩ j hb) hbC
  let v:Fin q→ℂ:=fun k=>f^[(childPhase i₀ k).val] Nnext.y
  have hV(k:Fin q):v k∈T k:=(hChild (childPhase i₀ k)).2.2.1
  obtain ⟨hVper,_⟩:=actual_next_state_anchor hd hr hyN Lmid Lnext N Nnext
  have hVP(k:Fin q):ExactPeriodicPoint d c (v k) (p*q):=exact_periodic_shift hVper _
  have hvNe(k:Fin q):f^[p*n] (v k)≠a:=by
    intro h
    have e:ExactPeriodicPoint d c a (p*q):=h ▸ exact_periodic_shift (hVP k) (p*n)
    have hlt:p<p*q:=by simpa only[Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hy.1
    exact hlt.ne (hAper.2.symm.trans e.2)
  have hReturn:f^[p*q] '' littleFill Lmid=littleFill Lmid:=
    actual_return_image_little_fill hd Lmid G.Ueq G.Vconn G.Vbounded G.zero
  have hWrong(k:Fin q)(hk:k≠j):f^[p*n] (v k)∉inside hd c a N.A N.B:=by
    have hInj':Injective ((childSuccessor hq)^[n]):=(childSuccessor_injective hq).iterate n
    have hKNe:((childSuccessor hq)^[n]) k≠j₀:=fun h=>hk (hInj' (h.trans hn.symm))
    have hVQ:=actual_phase_A_petal_iterate_maps hq Lmid hReturn i₀ k n (hTa k (hV k))
    have hOut:=hOutside _ hKNe ⟨hVQ,hvNe k⟩
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,N.A)) (𝓝[>]0) (𝓝 a):=by
      simp only[physicalStrip_eq_angle_ray];exact N.gap.1
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,N.B)) (𝓝[>]0) (𝓝 a):=by
      simp only[physicalStrip_eq_angle_ray];exact N.gap.2.1
    exact fun h=>disjoint_left.1 (dynamical_ray_pair_two_components hd hc.1 N.gap.2.2.1 N.gapWidth hAL hBL).2.2.1 h hOut
  have hAng(k:Fin q):∃θ:ℝ,θ∈landingAngles d hd c (v k):=by
    obtain ⟨Θ,hΘ,_,_,_⟩:=actual_phase_A_outer_angle_family hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext (childPhase i₀ k)
    exact ⟨Θ ⟨0,by omega⟩,hΘ _⟩
  choose θ hθ using hAng
  let I:Type:={k:Fin q//k≠j}
  have hΩf:IsPreconnected Ωᶜ:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier
    (St.jordan i₀).isOpen (St.jordan i₀).isJordanCurve_frontier.isConnected.isPreconnected
  obtain ⟨W,hWo,hWs,hWb,hWQ,hWR,hW⟩:=actual_forward_sheet_child_reservoir hd hc.1 N.gap.1 N.gap.2.1
    (St.jordan i₀).isOpen (St.jordan i₀).isBounded hΩf (hQΩ j) (hQG j)
    (hGeom.1 j).2.2.2.1 hRO (fun z hz=>(hHeight z hz).1) hR hPush hb hbC
    (fun k:I=>T k.val) (fun k=>(hChild (childPhase i₀ k.val)).1)
    (fun k=>(hChild (childPhase i₀ k.val)).2.1)
    (fun k=>(hTa k.val).trans (hQG k.val)) (fun k=>hD k.val k.property)
    (fun k=>v k.val) (fun k=>hV k.val) (fun k=>θ k.val) (fun k=>hθ k.val)
    (fun k=>hvNe k.val) (fun k=>hWrong k.val k.property)
  refine ⟨W,hWo,hWs,hWb,hWQ,hWR,hW.trans sdiff_subset,?_⟩
  intro k hk
  refine disjoint_left.2 ?_
  intro z hzW hzT
  exact (hW hzW).2 (mem_iUnion.2 ⟨⟨k,hk⟩,Or.inl hzT⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
