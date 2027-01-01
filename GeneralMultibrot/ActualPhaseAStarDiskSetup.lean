/-
Private general-degree Multibrot. Actual bounded-tail AL star disks:
one safe radial cut per gate of every actual old host, and one
physical star disk per old center. The entire obstacle is the outer
physical equipotential plus real flowers and real radial cuts.
-/
module
public import GeneralMultibrot.ActualCutCellSetup
public import GeneralMultibrot.ActualSplicedStarDisks
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import GeneralMultibrot.ActualSingleCellRefinement
public import GeneralMultibrot.ActualStarCellRefinement

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualSplicedStarDisks
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualSingleCellRefinement GeneralMultibrot.ActualStarCellRefinement
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarDiskSetup
set_option maxHeartbeats 2900000

/-- Every finite actual old host has the complete physical safe cuts,
with arbitrary finite forbidden lower-end points. -/
theorem actual_state_cut_cells {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (Bad:Fin p→Set ℂ) (hBad:∀i,(Bad i).Finite) :
    ∃ B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H,
      ∀(i:Fin p)(j:Fin (B i).m),(B i).lower j∉Bad i := by
  classical
  let i0:Fin p:=⟨0,hy.1⟩
  have hY:S.y∈X:=by
    have e:S.y∈X∩((criticalIter d c)^[i0.val+1] '' littleFill Lold):=by rw [S.contact i0];exact rfl
    exact e.1
  have hTwo:∃u v:ℝ,u∈oldAngles hd c X∧v∈oldAngles hd c X∧phaseAngle u≠phaseAngle v:=by
    obtain ⟨A,B,hA,hB,he⟩:=S.oldDividing _ hY
    exact ⟨A,B,mem_iUnion₂.2 ⟨S.y,hY,norm_phaseAngle _,hA⟩,mem_iUnion₂.2 ⟨S.y,hY,norm_phaseAngle _,hB⟩,he⟩
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hp⟩:=S.oldPeriods v hv
    exact ⟨k,hp,hc.2.1 _ _ hp.periodic⟩
  have hEach(i:Fin p):∃ B:CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H,
      ∀j:Fin B.m,B.lower j∉Bad i:=by
    obtain ⟨hK,_,_,_,_,_,hKU⟩:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub i
    obtain ⟨R,h,A,hs,hf,_,hl,_,⟨L⟩⟩:=actual_state_flower_annular_chart hd hq hc hy hH Lold Lnew O G S N hSub i
    exact actual_cut_cell_setup hd hc.1 hH S.oldFinite hOld hTwo (S.jordan i) hK hKU A hs hf hl L (hBad i)
  choose B hB using hEach
  exact ⟨B,hB⟩

/-- Physical obstacle of all actual flowers and standard radial cuts. -/
def obstacle {d p q:ℕ} {hd:2≤d} {c:ℂ} {H:ℝ} {X:Set ℂ}
    {Lold:LittleReturn d c p} {Lnew:LittleReturn d c (p*q)}
    (S:CellSystem hd c H Lold X)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H):Set ℂ:=
  (outer d c H∪⋃i:Fin p,actualFlower Lnew i)∪⋃i:Fin p,⋃j:Fin (B i).m,(B i).cut j

/-- The actual spliced geometry yields exactly one star disk for each
old dividing center. Its sector interval for each adjacent host is
the full genuine annular interval assigned by the gate theorem. -/
theorem actual_state_star_disks {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H) :
    let E:=obstacle (Lnew:=Lnew) S B
    let D:=fun x:↥X=>(Eᶜ∩star d hd c x.1)∪⋃i:Fin p,⋃j:Fin (B i).m,⋃(_ : ((B i).b j:ℂ)=x.1),(B i).sector j
    IsClosed E∧IsConnected E∧
      (∀x:↥X,D x=connectedComponentIn Eᶜ x.1∧IsSimplyConnected (D x))∧
      Pairwise (fun x y=>Disjoint (D x) (D y))∧(⋃x,D x)=Eᶜ := by
  classical
  dsimp only
  let Ω:=fun i:Fin p=>cell d hd c X H (S.sample i)
  let K:=fun i:Fin p=>actualFlower Lnew i
  let E:=obstacle (Lnew:=Lnew) S B
  let Y:=Eᶜ
  let C:=fun (i:Fin p)(j:Fin (B i).m)=>(B i).cut j
  let V:=fun (i:Fin p)(j:Fin (B i).m)=>(B i).sector j
  let I:=Σ i:Fin p,Fin (B i).m
  let Z:=fun a:I=>V a.1 a.2
  let b:=fun a:I=>(⟨((B a.1).b a.2:ℂ),((B a.1).b a.2).2.1⟩:↥X)
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub
  have hKO(i:Fin p):K i⊆Ω i:=(hGeo i).2.2.2.2.2.2
  have hΩfree(i:Fin p):Ω i⊆(truncatedCuts d hd c X H)ᶜ:=connectedComponentIn_subset _ _
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hp⟩:=S.oldPeriods v hv
    exact ⟨k,hp,hc.2.1 _ _ hp.periodic⟩
  have hOuter(i:Fin p)(j:Fin (B i).m):(B i).Q ((B i).r j)∈outer d c H:=by
    rw [(B i).gateUpper j]
    change H≤greenPotential d c (physicalStrip hd c (H,(B i).gatePoint ((B i).gate j)))
    rw [physicalStrip_green hd hc.1 hH]
  have hCutLo(i:Fin p)(j:Fin (B i).m):(B i).lower j∈C i j:=by
    change (B i).lower j∈closure ((B i).R '' cutStrip (B i).h ((B i).r j))
    rw [(B i).cutExact j]
    exact Or.inr (Or.inl rfl)
  have hCutUp(i:Fin p)(j:Fin (B i).m):(B i).Q ((B i).r j)∈C i j:=by
    change (B i).Q ((B i).r j)∈closure ((B i).R '' cutStrip (B i).h ((B i).r j))
    rw [(B i).cutExact j]
    exact Or.inr (Or.inr rfl)
  have hCutSub(i:Fin p)(j:Fin (B i).m):C i j⊆Ω i∪outer d c H:=by
    intro z hz
    change z∈closure ((B i).R '' cutStrip (B i).h ((B i).r j)) at hz
    rw [(B i).cutExact j] at hz
    rcases hz with hz|hz
    · obtain ⟨w,hw,rfl⟩:=hz
      exact Or.inl ((B i).ann.maps hw.1).1
    · rcases hz with hz|hz
      · exact Or.inl (hz.symm ▸ hKO i ((B i).lowerMem j))
      · exact Or.inr ((mem_singleton_iff.1 hz).symm ▸ hOuter i j)
  have hVSub(i:Fin p)(j:Fin (B i).m):V i j⊆Ω i\K i:=by
    intro z hz
    obtain ⟨w,hw,hwz⟩:=hz
    exact hwz ▸ (B i).ann.maps hw.1
  have hVCfree(i:Fin p)(j k:Fin (B i).m):Disjoint (V i j) (C i k):=by
    refine disjoint_left.2 ?_
    intro z hz hC
    change z∈closure ((B i).R '' cutStrip (B i).h ((B i).r k)) at hC
    rw [(B i).cutExact k] at hC
    rcases hC with hC|hC
    · have hPartition: z∈(Ω i\K i)\⋃k:Fin (B i).m,(B i).R '' cutStrip (B i).h ((B i).r k):=
        (B i).sectorPartition ▸ (mem_iUnion.2 ⟨j,hz⟩)
      exact hPartition.2 (mem_iUnion.2 ⟨k,hC⟩)
    · rcases hC with he|he
      · exact (hVSub i j hz).2 (he.symm ▸ (B i).lowerMem k)
      · exact hΩfree i (hVSub i j hz).1 (Or.inr ((mem_singleton_iff.1 he).symm ▸ hOuter i k))
  have hEclosed:IsClosed E:=((outer_isClosed hd c H).union
      (isClosed_iUnion_of_finite fun i=>(hGeo i).1.isClosed)).union
      (isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun j=>(B i).cutCompact j |>.isClosed)
  let z0:=physicalStrip hd c (H,0)
  have hz0:z0∈outer d c H:=by change H≤greenPotential d c z0;rw [physicalStrip_green hd hc.1 hH]
  have hzE:z0∈E:=Or.inl (Or.inl hz0)
  have hEc:IsConnected E:=by
    refine ⟨⟨z0,hzE⟩,isPreconnected_of_forall z0 ?_⟩
    intro z hz
    rcases hz with hz|hz
    · rcases hz with hz|hz
      · exact ⟨outer d c H,fun w hw=>Or.inl (Or.inl hw),hz0,hz,outer_preconnected hd hc.1 hH⟩
      · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        let j:Fin (B i).m:=⟨0,(B i).pos⟩
        let U:=outer d c H∪C i j
        have hU:IsPreconnected U:=(outer_preconnected hd hc.1 hH).union _ (hOuter i j) (hCutUp i j) ((B i).cutConnected j)
        refine ⟨U∪K i,?_,Or.inl (Or.inl hz0),Or.inr hi,hU.union _ (Or.inr (hCutLo i j)) ((B i).lowerMem j) (hGeo i).2.1⟩
        rintro w ((hw|hw)|hw)
        · exact Or.inl (Or.inl hw)
        · exact Or.inr (mem_iUnion₂.2 ⟨i,j,hw⟩)
        · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i,hw⟩))
    · obtain ⟨i,j,hij⟩:=mem_iUnion₂.1 hz
      refine ⟨outer d c H∪C i j,?_,Or.inl hz0,Or.inr hij,
        (outer_preconnected hd hc.1 hH).union _ (hOuter i j) (hCutUp i j) ((B i).cutConnected j)⟩
      rintro w (hw|hw)
      · exact Or.inl (Or.inl hw)
      · exact Or.inr (mem_iUnion₂.2 ⟨i,j,hw⟩)
  have hEb:¬IsBounded E:=fun he=>outer_unbounded hd hc.1 hH (he.subset fun _ hz=>Or.inl (Or.inl hz))
  have hS(x:↥X):IsClosed (star d hd c x.1):=by
    obtain ⟨k,hp,hμ⟩:=hOld _ x.2
    exact star_isClosed hd hc.1 (full_phases_finite_nonempty hd hc.1 hp hμ).1
  have hSelf(x:↥X):x.1∈star d hd c x.1:=by
    obtain ⟨k,hp,hμ⟩:=hOld _ x.2
    exact star_center_mem (full_phases_finite_nonempty hd hc.1 hp hμ).2
  have hSNo(x:↥X)(i:Fin p):Disjoint (star d hd c x.1) (Ω i):=
    disjoint_left.2 fun z hz hO=>hΩfree i hO (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hz⟩))
  have hSlice(x:↥X):Y∩star d hd c x.1=star d hd c x.1∩{z|greenPotential d c z<H}:=by
    ext z;constructor
    · rintro ⟨hz,hs⟩
      refine ⟨hs,?_⟩
      change greenPotential d c z<H
      exact lt_of_not_ge fun he=>hz (Or.inl (Or.inl he))
    · rintro ⟨hs,hg⟩
      change greenPotential d c z<H at hg
      refine ⟨?_,hs⟩
      rintro ((he|he)|he)
      · exact (not_le_of_gt hg) he
      · obtain ⟨i,hi⟩:=mem_iUnion.1 he
        exact disjoint_left.1 (hSNo x i) hs (hKO i hi)
      · obtain ⟨i,j,hij⟩:=mem_iUnion₂.1 he
        exact (hCutSub i j hij).elim (fun h=>disjoint_left.1 (hSNo x i) hs h) (not_le_of_gt hg)
  have hpY(x:↥X):x.1∈Y∩star d hd c x.1:=by
    rw [hSlice]
    obtain ⟨k,hp,hμ⟩:=hOld _ x.2
    have hxK:x.1∈filledJuliaSet d c:=by
      obtain ⟨u,hu⟩:=(full_phases_finite_nonempty hd hc.1 hp hμ).2
      have he:x.1∈filledJuliaSet d c∩star d hd c x.1:=by rw [star_filled_inter hd hc.1 ⟨u,hu⟩];exact rfl
      exact he.1
    exact ⟨hSelf x,by change greenPotential d c x.1<H;rw [greenPotential_zero_of_mem_filled hd hxK];exact hH⟩
  have hVS(i:Fin p)(j:Fin (B i).m):V i j⊆Y:=by
    intro z hz
    have hzU:=hVSub i j hz
    rintro ((he|he)|he)
    · exact hΩfree i hzU.1 (Or.inr he)
    · obtain ⟨k,hk⟩:=mem_iUnion.1 he
      by_cases he:k=i
      · exact hzU.2 (he ▸ hk)
      · exact disjoint_left.1 (S.disjoint he) (hKO k hk) hzU.1
    · obtain ⟨k,l,hl⟩:=mem_iUnion₂.1 he
      by_cases he:k=i
      · subst k
        exact disjoint_left.1 (hVCfree i j l) hz hl
      · exact (hCutSub k l hl).elim (fun hk=>disjoint_left.1 (S.disjoint he) hk hzU.1)
          (fun h=>hΩfree i hzU.1 (Or.inr h))
  have hVcover(i:Fin p):Y∩Ω i⊆⋃j:Fin (B i).m,V i j:=by
    rintro z ⟨hz,hzi⟩
    have hnK:z∉K i:=fun h=>hz (Or.inl (Or.inr (mem_iUnion.2 ⟨i,h⟩)))
    have hnC:z∉⋃j:Fin (B i).m,(B i).R '' cutStrip (B i).h ((B i).r j):=by
      intro he
      obtain ⟨j,hj⟩:=mem_iUnion.1 he
      exact hz (Or.inr (mem_iUnion₂.2 ⟨i,j,subset_closure hj⟩))
    exact (B i).sectorPartition.symm ▸ (show z∈(Ω i\K i)\⋃j:Fin (B i).m,(B i).R '' cutStrip (B i).h ((B i).r j) from ⟨⟨hzi,hnK⟩,hnC⟩)
  have hVClosure(i:Fin p)(j:Fin (B i).m):Y∩closure (V i j)⊆V i j∪star d hd c ((B i).b j:ℂ):=by
    rintro z ⟨hz,hcl⟩
    by_cases hzi:z∈Ω i
    · obtain ⟨k,hk⟩:=mem_iUnion.1 (hVcover i ⟨hz,hzi⟩)
      by_cases he:j=k
      · exact Or.inl (he.symm ▸ hk)
      · exact (disjoint_left.1 (((B i).sectorDisjoint he).closure_left ((B i).sectorOpen k)) hcl hk).elim
    · have hF:z∈frontier (Ω i):=by rw [(S.jordan i).isOpen.frontier_eq];exact ⟨closure_mono (fun _ h=>(hVSub i j h).1) hcl,hzi⟩
      have hOldZ:z∈oldCuts d hd c X:=by
        by_contra hno
        have hfree:z∈(truncatedCuts d hd c X H)ᶜ:=fun h=>h.elim hno (fun he=>hz (Or.inl (Or.inl he)))
        obtain ⟨k,hk⟩:=mem_iUnion.1 (S.cover.symm ▸ hfree)
        have hne:i≠k:=fun he=>hzi (he.symm ▸ hk)
        exact disjoint_left.1 ((S.disjoint hne).closure_left (S.jordan k).isOpen) (closure_mono (fun _ h=>(hVSub i j h).1) hcl) hk
      obtain ⟨x,hx,hxZ⟩:=mem_iUnion₂.1 hOldZ
      obtain ⟨s,hs,he⟩:=(B i).sectorUpper j ⟨hcl,hF⟩
      have hsL:(B i).r j<s:=by
        refine lt_of_le_of_ne hs.1 ?_
        intro hsEq
        have hzC:z∈C i j:=by rw [←he,←hsEq];exact hCutUp i j
        exact hz (Or.inr (mem_iUnion₂.2 ⟨i,j,hzC⟩))
      have hsR:s<(B i).r (j+1):=by
        refine lt_of_le_of_ne hs.2 ?_
        intro hsEq
        by_cases ht : j.val+1 < (B i).m
        · let k:Fin (B i).m:=⟨j.val+1,ht⟩
          have hQ:(B i).Q s=(B i).Q ((B i).r k):=congrArg (B i).Q hsEq
          exact hz (Or.inr (mem_iUnion₂.2 ⟨i,k,he ▸ (hQ.symm ▸ hCutUp i k)⟩))
        · let k:Fin (B i).m:=⟨0,(B i).pos⟩
          have hjm:j.val+1=(B i).m:=by omega
          have heq:s=(B i).r 0+1:=by rw [hsEq,hjm,(B i).period]
          have hQ:(B i).Q s=(B i).Q ((B i).r k):=by
            apply ((B i).Qfibers _ _).2
            exact ⟨-1,by rw [heq];simp [k]⟩
          exact hz (Or.inr (mem_iUnion₂.2 ⟨i,k,he ▸ (hQ.symm ▸ hCutUp i k)⟩))
      have hOwner: x=((B i).b j:ℂ):=(B i).ownerOnly j x hx ⟨z,⟨s,⟨hsL,hsR⟩,he⟩,hxZ⟩
      exact Or.inr (hOwner ▸ hxZ)
  letI:Finite ↥X:=S.oldFinite.to_subtype
  letI:Finite I:=inferInstance
  have hCov:Y⊆(⋃x:↥X,star d hd c x.1)∪⋃a:I,Z a:=by
    intro z hz
    by_cases h:z∈oldCuts d hd c X
    · obtain ⟨x,hx,hzX⟩:=mem_iUnion₂.1 h
      exact Or.inl (mem_iUnion.2 ⟨⟨x,hx⟩,hzX⟩)
    have hFree:z∈(truncatedCuts d hd c X H)ᶜ:=fun he=>he.elim h (fun hey=>hz (Or.inl (Or.inl hey)))
    obtain ⟨i,hi⟩:=mem_iUnion.1 (S.cover.symm ▸ hFree)
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hVcover i ⟨hz,hi⟩)
    exact Or.inr (mem_iUnion.2 ⟨⟨i,j⟩,hj⟩)
  have hZd:Pairwise (fun a b:I=>Disjoint (Z a) (Z b)):=by
    rintro ⟨i,j⟩ ⟨k,l⟩ hne
    by_cases he:i=k
    · subst k
      exact (B i).sectorDisjoint (fun e=>hne (by change j=l at e;subst l;rfl))
    · exact disjoint_left.2 (fun z hz hw=>disjoint_left.1 (S.disjoint he) (hVSub i j hz).1 (hVSub k l hw).1)
  have hZconn(a:I):IsPreconnected (Z a):=(cutSector_convex _ _ _).isPreconnected.image _
    ((B a.1).ann.holo.continuousOn.mono fun _ hz=>hz.1)
  obtain ⟨hD,hDd,hDU⟩:=spliced_star_disks_are_components hEclosed hEc hEb
    (fun x:↥X=>star d hd c x.1) Z b (fun x=>x.1) hS
    (fun x y hne=>star_disjoint hd hc.1 (fun he=>hne (Subtype.ext he)))
    (fun x=>(hSlice x).symm ▸ star_below_preconnected hd hc.1 hH) hpY hZconn
    (fun a=>hVS a.1 a.2) hZd (fun a x=>disjoint_left.2 fun z hz hx=>disjoint_left.1 (hSNo x a.1) hx (hVSub a.1 a.2 hz).1)
    (fun a=>(B a.1).sectorTouch a.2) (fun a=>hVClosure a.1 a.2) hCov
  have hEq:∀x:↥X,starDisk Y (fun x:↥X=>star d hd c x.1) Z b x=
      (Y∩star d hd c x.1)∪⋃i:Fin p,⋃j:Fin (B i).m,⋃(_ : ((B i).b j:ℂ)=x.1),V i j:=by
    intro x
    ext z;constructor
    · rintro (hz|hz)
      · exact Or.inl hz
      · obtain ⟨⟨i,j⟩,he,h⟩:=mem_iUnion₂.1 hz
        exact Or.inr (mem_iUnion₂.2 ⟨i,j,mem_iUnion.2 ⟨congrArg Subtype.val he,h⟩⟩)
    · rintro (hz|hz)
      · exact Or.inl hz
      · obtain ⟨i,j,hij⟩:=mem_iUnion₂.1 hz
        obtain ⟨he,h⟩:=mem_iUnion.1 hij
        exact Or.inr (mem_iUnion₂.2 ⟨⟨i,j⟩,Subtype.ext he,h⟩)
  refine ⟨hEclosed,hEc,?_,?_,?_⟩
  · intro x
    rw [←hEq]
    exact hD x
  · intro x y hne
    rw [←hEq,←hEq]
    exact hDd hne
  · change (⋃x:↥X,(Y∩star d hd c x.1)∪⋃i:Fin p,⋃j:Fin (B i).m,⋃(_ : ((B i).b j:ℂ)=x.1),V i j)=Y
    calc _ = ⋃x:↥X,starDisk Y (fun x:↥X=>star d hd c x.1) Z b x := iUnion_congr fun x=>(hEq x).symm
      _ = Y := hDU

end GeneralMultibrot.ActualPhaseAStarDiskSetup
