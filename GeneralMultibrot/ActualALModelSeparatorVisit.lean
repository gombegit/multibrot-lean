/- Reconstructed S2: actual outer separator census and literal
contact-gap visits. An actual selected star label is attached to each
gap just once; separate separators must force separate actual gaps.
Fresh integrated verification pending. -/
module
public import GeneralMultibrot.ActualALModelInverseStarGeometry
public import GeneralMultibrot.CanonicalActualSeparatorGapVisit
public import GeneralMultibrot.ActualPhaseAStarVisits
public import GeneralMultibrot.ActualPhaseAOrbitCellIncidence
public import GeneralMultibrot.ActualOldCriticalGate

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAOuterGrowth GeneralMultibrot.ActualPhaseAStarVisits
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.CanonicalActualSeparatorGapVisit
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOuterCellSeparators
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.ActualSingleCellRefinement GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALModelSeparatorVisit
set_option maxHeartbeats 3500000

/-- A new actual separator in one old host cannot cut any other
old host; the truncated true ray star remains in its own host.
The other adjacent host therefore lies on the side of the shared
old boundary center. -/
theorem actual_new_separator_other_host_same_side {d:ℕ}(hd:2≤d){a v x s r:ℂ}
    (ha:a∈multibrotSet d){H:ℝ}(hH:0<H){X:Set ℂ}
    (hv:v∈cell d hd a X H s)(hxK:x∈filledJuliaSet d a)
    (hxCl:x∈closure (cell d hd a X H r))
    (hDis:Disjoint (cell d hd a X H s) (cell d hd a X H r))
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a v)(hB:B∈landingAngles d hd a v)
    (hx:x∈inside hd a v A B):
    cell d hd a X H r⊆inside hd a v A B:=by
  let U:=cell d hd a X H s
  let V:=cell d hd a X H r
  have hPh:(phases d hd a v).Nonempty:=⟨phaseAngle A,norm_phaseAngle A,hA⟩
  have hvNo:v∉truncatedCuts d hd a X H:=connectedComponentIn_subset _ _ hv
  have hvX:v∉X:=fun h=>hvNo (Or.inl (mem_iUnion₂.2 ⟨v,h,star_center_mem hPh⟩))
  have hvH:greenPotential d a v<H:=lt_of_not_ge (fun h=>hvNo (Or.inr h))
  have hTr:star d hd a v∩{z|greenPotential d a z<H}⊆(truncatedCuts d hd a X H)ᶜ:=by
    rintro z ⟨hs,hg⟩ (hOld|hOut)
    · obtain ⟨u,hu,huS⟩:=mem_iUnion₂.1 hOld
      exact disjoint_left.1 (star_disjoint hd ha (show v≠u from fun he=>hvX (he.symm ▸ hu))) hs huS
    · change H≤greenPotential d a z at hOut
      exact (not_le_of_gt hg) hOut
  have hStar:star d hd a v∩{z|greenPotential d a z<H}⊆U:=by
    change _⊆connectedComponentIn (truncatedCuts d hd a X H)ᶜ s
    rw[connectedComponentIn_eq hv]
    exact (star_below_preconnected hd ha hH).subset_connectedComponentIn ⟨star_center_mem hPh,hvH⟩ hTr
  have hNo:Disjoint V (star d hd a v):=by
    refine disjoint_left.2 ?_
    intro z hz hS
    have hzg:greenPotential d a z<H:=lt_of_not_ge (fun h=>connectedComponentIn_subset _ _ hz (Or.inr h))
    exact disjoint_left.1 hDis (hStar ⟨hS,hzg⟩) hz
  have hA':Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>] 0) (𝓝 v):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  have hB':Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>] 0) (𝓝 v):=by
    simp only[physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd ha hAB hB1 hA' hB'
  intro z hz
  have hzNo:z∈(cut hd a v A B)ᶜ:=fun h=>disjoint_left.1 hNo hz
    (union_subset (ray_sub_star hd hA) (ray_sub_star hd hB) h)
  rcases (hCov.symm ▸ hzNo : z∈inside hd a v A B∪outside hd a v A B) with h|h
  · exact h
  · exact (actual_ray_separator_forces_star_in_host hd ha isPreconnected_connectedComponentIn hxK hxCl hz
      ⟨A,B,hAB,hB1,hA,hB,hx,h⟩ hNo).elim

/-- The h new separating vertices from actual Phase A and the
old common boundary center are h+1 distinct actual inverse centers.
All separate the literal two next flowers in the two adjacent old
hosts; the statement does not replace a flower by its periodic center. -/
theorem actual_AL_outer_model_separating_centers {d p q:ℕ}(hd:2≤d)(hq:2≤q){a y:ℂ}
    (ha:a∈RepellingInfinite d)(hy:ExactPeriodicPoint d a y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d a p)(Lnew:LittleReturn d a (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S:CellSystem hd a H Lold X)
    (N:CellSystem hd a H Lnew (X∪range (fun k:Fin p=>(criticalIter d a)^[k.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (i j:Fin p)(hij:i≠j){x:ℂ}
    (hx:x∈X∩frontier (cell d hd a X H (S.sample i)))
    (hxj:x∈frontier (cell d hd a X H (S.sample j)))
    (hxNe:x≠(criticalIter d a)^[i.val] S.y)(h:ℕ):
    ∃Y:Finset ℂ,Y.card=h+1∧∀v∈Y,
      ((criticalIter d a)^[h*p]) v∈X∧
      ∀z∈actualFlower Lnew j,∀w∈actualFlower Lnew i,RaySeparates hd a v z w:=by
  classical
  let f:=criticalIter d a
  let Ω:=fun k:Fin p=>cell d hd a X H (S.sample k)
  have hGeo:=actual_state_next_flowers hd hq ha hy hH Lold Lnew O G S N hSub
  obtain ⟨Y,hY,hSep⟩:=actual_state_outer_separates_next_flower hd hq ha hy hH
    Lold Lnew O G S N hSub i hx hxNe h
  obtain ⟨k,hk,hP⟩:=S.oldPeriods x hx.1
  have hxK:x∈filledJuliaSet d a:=(actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  have hOld(v:ℂ)(hv:v∈X):∃r,ExactPeriodicPoint d a v r∧1<‖cycleMultiplier d a v r‖:=by
    obtain ⟨r,hr,hR⟩:=S.oldPeriods v hv
    exact ⟨r,hR,ha.2.1 _ _ hR.periodic⟩
  obtain ⟨P,Q,hP',hQ',hNe⟩:=S.oldDividing x hx.1
  have hDiv:DividingMark hd a x:=⟨p,hy.1,P,Q,hP',hQ',hNe,(S.oldFullReturn x hx.1).2 P hP'⟩
  have hxNo:x∉Ω i:=by
    intro hxi
    exact connectedComponentIn_subset _ _ hxi (Or.inl (mem_iUnion₂.2 ⟨x,hx.1,star_center_mem
      ⟨phaseAngle P,norm_phaseAngle P,hP'⟩⟩))
  have hxY:x∉Y:=fun hxY=>hxNo (hSep x hxY).1
  have hFix:∀s:ℕ,(f^[p])^[s] x=x:=by
    intro s;induction s with
    | zero=>rfl
    | succ s ih=>rw[iterate_succ_apply',ih,(S.oldFullReturn x hx.1).1]
  have hxF:f^[h*p] x∈X:=by rw[Nat.mul_comm,iterate_mul,hFix];exact hx.1
  obtain ⟨A,B,hAB,hB1,hA,hB,hU,hV⟩:=actual_adjacent_cells_separated_at_common_center hd ha.1 hH S.oldFinite hOld
    hDiv hx.1 hxK (mem_connectedComponentIn (S.sampleFree j)) (mem_connectedComponentIn (S.sampleFree i))
    (S.disjoint hij.symm) (frontier_subset_closure hxj) (frontier_subset_closure hx.2)
  refine ⟨insert x Y,by rw[Finset.card_insert_of_notMem hxY,hY],?_⟩
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl|hv
  · exact ⟨hxF,fun z hz w hw=>⟨A,B,hAB,hB1,hA,hB,hU ((hGeo j).2.2.2.2.2.2 hz),hV ((hGeo i).2.2.2.2.2.2 hw)⟩⟩
  · obtain ⟨hvΩ,hvF,hvSep⟩:=hSep v hv
    refine ⟨hvF,?_⟩
    intro z hz w hw
    obtain ⟨C,D,hCD,hD1,hC,hD,hxU,hwV⟩:=hvSep w hw
    have hzU:=actual_new_separator_other_host_same_side hd ha.1 hH hvΩ hxK
      (frontier_subset_closure hxj) (S.disjoint hij) hCD hD1 hC hD hxU ((hGeo j).2.2.2.2.2.2 hz)
    exact ⟨C,D,hCD,hD1,hC,hD,hzU,hwV⟩


/-- A real selected gap registry which already preserves actual endpoint
islands must assign a gap to each actual separating center. The fine
islands are complete physical inverse components of the named flowers.
The conclusion identifies the SAME preselected star label. -/
theorem actual_AL_model_separator_visit {d t:ℕ}(hd:2≤d){a:ℂ}
    (ha:a∈multibrotSet d){H:ℝ}(hH:0<H){X:Set ℂ}(D:↥X→Set ℂ)
    (hD:∀x:↥X,IsOpen (D x)∧IsSimplyConnected (D x)∧Bornology.IsBounded (D x)∧
      x.1∈D x∧D x⊆(criticalValueSet d a t)ᶜ∧
      star d hd a x.1∩{z|greenPotential d a z<H}⊆D x∧D x⊆{z|greenPotential d a z<H})
    (hDis:Pairwise (fun x y=>Disjoint (D x) (D y)))
    {ι κ:Type*}(B:κ→Set ℂ)(b:ι→κ)(z:ι→ℂ)
    (hMiss:∀k,Disjoint (oldCuts d hd a X) (B k))
    (hSeed:∀i,((criticalIter d a)^[t]) (z i)∈B (b i))
    (γ:C(I,ℂ))(ν:I×I→Option (↥(((criticalIter d a)^[t])⁻¹'X)))
    (v:↥(((criticalIter d a)^[t])⁻¹'X)):
    let K:=fun i=>connectedComponentIn (((criticalIter d a)^[t])⁻¹'B (b i)) (z i)
    let Z:=⋃i,K i
    IsClosed Z→γ 0∈Z→γ 1∈Z→RaySeparates hd a v.1 (γ 0) (γ 1)→
    (∀st∈actualContactGaps (γ⁻¹'Z),
      match ν st with
      | none=>∃i,γ st.1∈K i∧γ st.2∈K i
      | some w=>∃i j,∃β:C(I,ℂ),γ st.1∈K i∧γ st.2∈K j∧β 0∈K i∧β 1∈K j∧
        (∀s∈Ioo (0:I) 1,β s∈modelInverseStar (t:=t) a X D w))→
    ∃st∈actualContactGaps (γ⁻¹'Z),ν st=some v:=by
  intro K Z hZ h0 h1 hSep hType
  obtain ⟨A,C,hAC,hC1,hA,hC,hStart,hFinish⟩:=hSep
  let U:=inside hd a v.1 A C
  let V:=outside hd a v.1 A C
  have hPh:(phases d hd a v.1).Nonempty:=⟨phaseAngle A,norm_phaseAngle A,hA⟩
  have hA':Tendsto (fun s=>physicalStrip hd a (s,A)) (𝓝[>] 0) (𝓝 v.1):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  have hC':Tendsto (fun s=>physicalStrip hd a (s,C)) (𝓝[>] 0) (𝓝 v.1):=by
    simp only[physicalStrip_eq_angle_ray];exact hC
  obtain ⟨hU,hV,hUV,hCov,_,_⟩:=dynamical_ray_pair_two_components hd ha hAC hC1 hA' hC'
  have hSide(i:ι):K i⊆U∨K i⊆V:=actual_model_fine_component_side (t:=t) hd ha (hMiss (b i))
    v hAC hC1 hA hC (hSeed i)
  have hZside:Z⊆U∪V:=by
    intro u hu
    obtain ⟨i,hi⟩:=mem_iUnion.1 hu
    exact (hSide i).elim (fun h=>Or.inl (h hi)) (fun h=>Or.inr (h hi))
  obtain ⟨st,hst,hsU,htV⟩:=actual_opposite_contact_gap γ hZ hU hV hUV hZside ⟨h0,hStart⟩ ⟨h1,hFinish⟩
  have hType' := hType st hst
  cases he:ν st with
  | none=>
    rw[he] at hType'
    obtain ⟨i,hi,hj⟩:=hType'
    rcases hSide i with h|h
    · exact (disjoint_left.1 hUV (h hj) htV).elim
    · exact (disjoint_left.1 hUV hsU (h hi)).elim
  | some w=>
    rw[he] at hType'
    obtain ⟨i,j,β,hi,hj,hβ0,hβ1,hβ⟩:=hType'
    have hI:K i⊆U:=(hSide i).resolve_right (fun h=>disjoint_left.1 hUV hsU (h hi))
    have hJ:K j⊆V:=(hSide j).resolve_left (fun h=>disjoint_left.1 hUV (h hj) htV)
    have hw:w=v:=by
      by_contra hne
      have hNo:=actual_model_other_inverse_star_avoids hd ha hH D hD hDis v w hne hPh
      have hRan:range β⊆U∪V:=by
        rintro _ ⟨s,rfl⟩
        by_cases hs:s∈Ioo (0:I) 1
        · rw[show U∪V=(cut hd a v.1 A C)ᶜ from hCov]
          exact fun h=>disjoint_left.1 hNo (hβ s hs)
            (union_subset (ray_sub_star hd hA) (ray_sub_star hd hC) h)
        · have h:s=0∨s=1:=by
            rcases eq_or_lt_of_le s.2.1 with h|h0
            · exact Or.inl (Subtype.ext h.symm)
            rcases eq_or_lt_of_le s.2.2 with h|h1
            · exact Or.inr (Subtype.ext h)
            exact (hs ⟨h0,h1⟩).elim
          rcases h with rfl|rfl
          · exact Or.inl (hI hβ0)
          · exact Or.inr (hJ hβ1)
      have hCon:IsPreconnected (range β):=isPreconnected_range β.continuous
      have hLeft:=hCon.subset_left_of_subset_union hU hV hUV hRan ⟨β 0,mem_range_self _,hI hβ0⟩
      exact disjoint_left.1 hUV (hLeft (mem_range_self (1:I))) (hJ hβ1)
    exact ⟨st,hst,he.trans (congrArg some hw)⟩

/-- Finite distinct true separators produce that many distinct genuine
contact gaps. Because the same fixed selected label is used throughout,
a gap cannot be counted twice for different separating centers. -/
theorem actual_AL_distinct_selected_visits {Y:Type*} [TopologicalSpace Y]
    {κ:Type*}(γ:C(I,Y))(Z:Set Y)(ν:I×I→Option κ)(C:Finset κ)
    (h:∀x∈C,∃st∈actualContactGaps (γ⁻¹'Z),ν st=some x):
    ∃S:Finset (I×I),S.card=C.card∧(∀st∈S,st∈actualContactGaps (γ⁻¹'Z))∧
      ∀x∈C,∃st∈S,ν st=some x:=by
  classical
  have hh:∀x:↥(C:Set κ),∃st,st∈actualContactGaps (γ⁻¹'Z)∧ν st=some x.1:=
    fun x=>h x.1 x.2
  choose e he hv using hh
  have hInj:Injective e:=by
    intro x y hxy
    apply Subtype.ext
    exact Option.some.inj ((hv x).symm.trans (hxy.symm ▸ hv y))
  refine ⟨C.attach.image e,by rw[Finset.card_image_of_injective _ hInj,Finset.card_attach],?_,?_⟩
  · intro st hst
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.1 hst
    exact he x
  · intro x hx
    let y:↥(C:Set κ):=⟨x,hx⟩
    exact ⟨e y,Finset.mem_image.2 ⟨y,Finset.mem_attach C y,rfl⟩,hv y⟩

end GeneralMultibrot.ActualALModelSeparatorVisit
