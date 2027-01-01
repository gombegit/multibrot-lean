/-
Private general-degree Multibrot. AL3.5/S2 cuts the whole true flower,
not merely its center. The flower is the actual finite union of the
next little phases over the same old residue. Genuine contact data
exclude every earlier star and all its full-p return preimages.
-/
module
public import GeneralMultibrot.ActualPhaseAOuterGrowth
public import GeneralMultibrot.ActualPhaseAInnerNoCut

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualRawStripRelativeFiber
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualOuterFirstSeparator GeneralMultibrot.ActualOuterSeparatorGrowth
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.ActualPhaseAOuterGrowth
open GeneralMultibrot.ActualPhaseAInnerNoCut GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldCriticalGate
noncomputable section
namespace GeneralMultibrot.ActualPhaseAFlowerGrowth
set_option maxHeartbeats 2600000

def actualFlower {d p q:ℕ} {c:ℂ} (Lnew:LittleReturn d c (p*q)) (i:Fin p) : Set ℂ :=
  ⋃j:Fin q,(criticalIter d c)^[j.val*p+i.val+1] '' littleFill Lnew

/-- No unmarked choice of the next anchor is needed: the new state's
minimal phase period excludes all old vertices, and its genuine
contact field locates it on the newly added exact p-orbit. -/
theorem actual_next_state_anchor {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hy:ExactPeriodicPoint d c y p) {H:ℝ} {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))) :
    ExactPeriodicPoint d c N.y p∧N.y∈criticalIter d c '' littleFill Lnew := by
  let f:=criticalIter d c
  have hp:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hpLt:p<p*q:=by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp
  let t:Fin (p*q):=⟨0,hpq⟩
  have e:N.y∈(X∪range (fun i:Fin p=>f^[i.val] y))∩(f^[t.val+1] '' littleFill Lnew):=by
    rw [N.contact t]
    exact rfl
  have hNot:N.y∉X:=fun h=>not_le_of_gt hpLt (N.phaseMinimal p hp ((S.oldFullReturn _ h).2 N.A N.gap.1))
  obtain ⟨i,hi⟩:=e.1.resolve_left hNot
  exact ⟨hi ▸ exact_periodic_shift hy i.val,by simpa only [t,Nat.zero_add,iterate_one] using e.2⟩

/-- True next-child flowers over all old phases, compact connected,
their actual next dividing center included, old boundary markers
excluded, full p-return invariant, and physically inside their own
old open host. -/
theorem actual_state_next_flowers {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold) :
    ∀i:Fin p,let B:=actualFlower Lnew i
      IsCompact B∧IsPreconnected B∧(criticalIter d c)^[i.val] N.y∈B∧
      B⊆(criticalIter d c)^[i.val+1] '' littleFill Lold∧
      Disjoint B X∧MapsTo ((criticalIter d c)^[p]) B B∧
      B⊆cell d hd c X H (S.sample i) := by
  classical
  let f:=criticalIter d c
  have hp:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨hP,hY⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  let K:=fun i:Fin p=>f^[i.val+1] '' littleFill Lold
  let b:=fun i:Fin p=>f^[i.val] N.y
  let C:=fun (i:Fin p)(j:Fin q)=>f^[j.val*p+i.val+1] '' littleFill Lnew
  let B:=fun i:Fin p=>actualFlower Lnew i
  have hGeo(i:Fin p):=actual_relative_marked_children_geometry hd hq i.isLt hc hP Lold Lnew
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hY N.gap.1 N.phaseFixed N.phaseMinimal
  have hBcompact(i:Fin p):IsCompact (B i):=isCompact_iUnion fun j=>(hGeo i).1 j |>.2.2.1
  have hBconn(i:Fin p):IsPreconnected (B i):=by
    change IsPreconnected (⋃j:Fin q,C i j)
    exact isPreconnected_iUnion ⟨b i,mem_iInter.2 fun j=>(hGeo i).1 j |>.2.1⟩ (fun j=>(hGeo i).1 j |>.2.2.2.1)
  have hbB(i:Fin p):b i∈B i:=mem_iUnion.2 ⟨⟨0,by omega⟩,(hGeo i).1 _ |>.2.1⟩
  have hBK(i:Fin p):B i⊆K i:=iUnion_subset fun j=>(hGeo i).1 j |>.1
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hvP⟩:=S.oldPeriods v hv
    exact ⟨k,hvP,hc.2.1 _ _ hvP.periodic⟩
  have hKglob(i:Fin p):K i⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzK:=littleCycle_subset_filled hp Lold (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=
      fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) hzK
  have hNo(i:Fin p):Disjoint (B i) X:=by
    refine disjoint_left.2 ?_
    intro z hz hzX
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    have hlt:j.val*p+i.val<p*q:=by
      calc j.val*p+i.val<(j.val+1)*p:=by rw [Nat.add_mul,one_mul];have hi:=i.isLt;omega
      _≤q*p:=Nat.mul_le_mul_right _ j.isLt
      _=p*q:=Nat.mul_comm _ _
    let t:Fin (p*q):=⟨j.val*p+i.val,hlt⟩
    have e:z∈(X∪range (fun i:Fin p=>f^[i.val] y))∩(f^[t.val+1] '' littleFill Lnew):=⟨Or.inl hzX,hj⟩
    rw [N.contact t] at e
    have hZ:ExactPeriodicPoint d c z p:=(mem_singleton_iff.1 e).symm ▸ exact_periodic_shift hP t.val
    obtain ⟨m,hm,hOldP⟩:=S.oldPeriods _ hzX
    exact (Nat.ne_of_lt hm) (hOldP.2.symm.trans hZ.2)
  have hRet(i:Fin p):MapsTo (f^[p]) (B i) (B i):=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    obtain ⟨w,hw,rfl⟩:=hj
    change f^[p] (f^[j.val*p+i.val+1] w)∈B i
    rw [←iterate_add_apply]
    by_cases h:j.val+1<q
    · let k:Fin q:=⟨j.val+1,h⟩
      have he:p+(j.val*p+i.val+1)=k.val*p+i.val+1:=by dsimp [k];rw [Nat.add_mul,one_mul];omega
      rw [he]
      exact mem_iUnion.2 ⟨k,mem_image_of_mem _ hw⟩
    · have he:j.val+1=q:=by have hj:=j.isLt;omega
      have hsum:p+(j.val*p+i.val+1)=i.val+1+p*q:=by
        have ee:=congrArg (fun k:ℕ=>p*k) he
        change p*(j.val+1)=p*q at ee
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm p j.val] at ee
        omega
      rw [hsum,iterate_add_apply]
      exact mem_iUnion.2 ⟨⟨0,by omega⟩,by simpa only [Nat.zero_mul,Nat.zero_add] using mem_image_of_mem (f^[i.val+1]) (littleFill_return_invariant Lnew hw)⟩
  have hOwn:=actual_new_mark_only_in_own_host hd hc.1 hH S.oldFinite hOld S.sampleFree hKglob S.capture S.disjoint S.cover
    (fun i=>hBK i (hbB i)) (fun i hv=>disjoint_left.1 (hNo i) (hbB i) hv)
  intro i
  refine ⟨hBcompact i,hBconn i,hbB i,hBK i,hNo i,hRet i,?_⟩
  have hBfree:B i⊆(truncatedCuts d hd c X H)ᶜ:=by
    intro w hw he
    rcases he with he|he
    · obtain ⟨v,hv,hwV⟩:=mem_iUnion₂.1 he
      obtain ⟨m,hm,hRep⟩:=hOld v hv
      have e:w∈filledJuliaSet d c∩star d hd c v:=⟨hKglob i (hBK i hw),hwV⟩
      rw [star_filled_inter hd hc.1 (full_phases_finite_nonempty hd hc.1 hm hRep).2] at e
      exact disjoint_left.1 (hNo i) hw ((mem_singleton_iff.1 e).symm ▸ hv)
    · change H≤greenPotential d c w at he
      rw [greenPotential_zero_of_mem_filled hd (hKglob i (hBK i hw))] at he
      linarith
  change B i⊆connectedComponentIn (truncatedCuts d hd c X H)ᶜ (S.sample i)
  rw [connectedComponentIn_eq (hOwn.1 i)]
  exact (hBconn i).subset_connectedComponentIn (hbB i) hBfree

/-- Actual fixed-time separators separate the ENTIRE flower from the
outer adjacent center, because the whole flower survives the full
old-period return and misses X. -/
theorem actual_state_outer_separates_next_flower {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (i:Fin p) {x:ℂ} (hx:x∈X∩frontier (cell d hd c X H (S.sample i)))
    (hxNe:x≠(criticalIter d c)^[i.val] S.y) :
    ∀h:ℕ,∃Y:Finset ℂ,Y.card=h∧∀w∈Y,
      w∈cell d hd c X H (S.sample i)∧(criticalIter d c)^[h*p] w∈X∧
      ∀z∈actualFlower Lnew i,RaySeparates hd c w x z := by
  let f:=criticalIter d c
  let B:=actualFlower Lnew i
  let b:=f^[i.val] N.y
  obtain ⟨hP,hY⟩:=actual_next_state_anchor hd hq hy Lold Lnew S N
  obtain ⟨hBc,hBconn,hbB,hBK,hBX,hBret,hBΩ⟩:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub i
  have hyOld:N.y∈f '' littleFill Lold:=image_mono hSub hY
  intro h
  obtain ⟨Y,hCard,hY'⟩:=actual_state_outer_growth hd hc hH Lold S hP hyOld i hx hxNe h
  refine ⟨Y,hCard,?_⟩
  intro w hw
  obtain ⟨hwΩ,hwF,hSep⟩:=hY' w hw
  have hwNo:w∉B:=by
    intro hwB
    exact disjoint_left.1 hBX ((hBret.iterate h) hwB) (show (f^[p])^[h] w∈X by rw [←iterate_mul,Nat.mul_comm];exact hwF)
  have hKglob:B⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨a,ha,rfl⟩:=hBK hz
    have haK:=littleCycle_subset_filled hP.1 Lold (mem_littleCycle.2 ⟨0,hP.1,a,ha,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=
      fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) haK
  obtain ⟨A,D,hAD,hD1,hA,hD,hxU,hbV⟩:=hSep
  have hNo:Disjoint B (star d hd c w):=by
    refine disjoint_left.2 ?_
    intro z hz hzW
    have e:z∈filledJuliaSet d c∩star d hd c w:=⟨hKglob hz,hzW⟩
    rw [star_filled_inter hd hc.1 (show (phases d hd c w).Nonempty from ⟨phaseAngle A,norm_phaseAngle A,hA⟩)] at e
    exact hwNo ((mem_singleton_iff.1 e) ▸ hz)
  have hBside:B⊆outside hd c w A D:=by
    change B⊆connectedComponentIn (cut hd c w A D)ᶜ _
    rw [connectedComponentIn_eq hbV]
    exact hBconn.subset_connectedComponentIn hbB (fun z hz he=>disjoint_left.1 hNo hz
      (union_subset (ray_sub_star hd hA) (ray_sub_star hd hD) he))
  exact ⟨hwΩ,hwF,fun z hz=>⟨A,D,hAD,hD1,hA,hD,hxU,hBside hz⟩⟩

end GeneralMultibrot.ActualPhaseAFlowerGrowth
