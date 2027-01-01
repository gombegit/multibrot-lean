/-
Exact DL (2.0') for a finite connected union of true little
petals/inverse petals with noncut shared marks. Choose an actual
adjacent sector hitting as few physical petals as possible; a hit
forces a strictly smaller marked sector via genuine one-point cuts.
-/
module
public import GeneralMultibrot.ActualDLMaximalPruning
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.ActualGenericPuzzleJordan
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualAdjacentStarCellRefinement
namespace GeneralMultibrot.ActualDLFinitePetalUnion
set_option maxHeartbeats 2000000

def AttachedAdjacent {d:ℕ}(hd:2≤d)(c:ℂ)(E:Set ℂ):Prop:=
  ∀z∈filledJuliaSet d c\E,∃R:RaySector hd c,R.x∈E∧NextGap (landingAngles d hd c R.x) R.A R.B∧
    z∈R.reg∧Disjoint E R.reg

/-- Adjacent refinement of an actual attaching sector at any
finite lattice ray portrait. It remains wholly in the original
physical sector because its open side avoids the complete ray star. -/
theorem actual_refine_attachment_to_adjacent {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {E:Set ℂ}(hE:Attached hd c E)
    (hPortrait:∀x∈E,(phases d hd c x).Finite∧∃D:ℝ,0<D∧
      ∀s∈landingAngles d hd c x,∃j:ℤ,s=(j:ℝ)/D):
    AttachedAdjacent hd c E:=by
  intro z hz
  obtain ⟨R,hx,hzR,hDis,hCl⟩:=hE z hz
  obtain ⟨hFin,D,hD,hLat⟩:=hPortrait R.x hx
  have hZ:z∉star d hd c R.x:=by
    intro h
    have hF:=star_filled_inter hd hc (show (phases d hd c R.x).Nonempty from ⟨phaseAngle R.A,norm_phaseAngle _,R.Al⟩)
    have he:z=R.x:=mem_singleton_iff.1 (hF ▸ (show z∈filledJuliaSet d c∩star d hd c R.x from ⟨hz.1,h⟩))
    exact hz.2 (he.symm ▸ hx)
  have hne:phaseAngle R.A≠phaseAngle R.B:=phaseAngle_ne_of_strict_turn R.AB R.B1
  obtain ⟨A,B,hAB,hB1,hzU⟩:=actual_point_inside_finite_lattice_star_sector hd hc hFin hD hLat R.Al R.Bl hne hZ
  let S:RaySector hd c:=⟨R.x,A,B,hAB.2.2.1,hB1,hAB.1,hAB.2.1⟩
  have hNo:=complete_star_avoids_adjacent_sector hd hc hAB hB1
  have hSub:S.reg⊆R.reg:=by
    have he:R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ z:=connectedComponentIn_eq hzR
    rw[he]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzU (fun w hw hcut=>
      disjoint_left.1 hNo (union_subset (ray_sub_star hd R.Al) (ray_sub_star hd R.Bl) hcut) hw)
  exact ⟨S,hx,hAB,hzU,hDis.mono subset_rfl hSub⟩

/-- If a connected finite union meets an open ray sector at a point
but also contains its vertex, at least one actual petal contains
that vertex and meets the open sector. -/
theorem actual_union_sector_incident_petal {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}[Finite ι](K:ι→Set ℂ)(hKc:∀i,IsCompact (K i))(hKp:∀i,IsPreconnected (K i))
    (hKG:∀i,K i⊆filledJuliaSet d c)(hE:IsPreconnected (⋃i,K i))
    (R:RaySector hd c)(hx:R.x∈⋃i,K i)(hHit:((⋃i,K i)∩R.reg).Nonempty):
    ∃i:ι,R.x∈K i∧(K i∩R.reg).Nonempty:=by
  classical
  by_contra! h
  let I:Set ι:={i|(K i∩R.reg).Nonempty}
  let U:=⋃i∈I,K i
  let V:=⋃i∈Iᶜ,K i
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hIn(i:ι)(hi:i∈I):K i⊆R.reg:=by
    have hxN:R.x∉K i:=fun h'=>by
      have he:=h i h'
      have hi':(K i∩R.reg).Nonempty:=hi
      rw[he] at hi'
      exact Set.not_nonempty_empty hi'
    obtain ⟨w,hw,hwR⟩:=hi
    have hAvoid:K i⊆(cut hd c R.x R.A R.B)ᶜ:=by
      intro z hz hcut
      have he:z=R.x:=mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c R.x R.A R.B from ⟨hKG i hz,hcut⟩))
      exact hxN (he ▸ hz)
    have he:R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ w:=connectedComponentIn_eq hwR
    rw[he]
    exact (hKp i).subset_connectedComponentIn hw hAvoid
  have hUr:U⊆R.reg:=by
    intro z hz
    obtain ⟨i,hi,hzK⟩:=mem_iUnion₂.1 hz
    exact hIn i hi hzK
  have hVr:Disjoint V R.reg:=disjoint_left.2 (fun z hz hzR=>by
    obtain ⟨i,hi,hzK⟩:=mem_iUnion₂.1 hz
    exact hi ⟨z,hzK,hzR⟩)
  have hUV:Disjoint U V:=(hVr.symm.mono hUr subset_rfl)
  have hUnion:(⋃i,K i)=U∪V:=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      by_cases h:i∈I
      · exact Or.inl (mem_iUnion₂.2 ⟨i,h,hi⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i,h,hi⟩)
    · rintro (hz|hz)
      · obtain ⟨i,hi,hiK⟩:=mem_iUnion₂.1 hz;exact mem_iUnion.2 ⟨i,hiK⟩
      · obtain ⟨i,hi,hiK⟩:=mem_iUnion₂.1 hz;exact mem_iUnion.2 ⟨i,hiK⟩
  have hUc:IsClosed U:=(Set.toFinite I).isClosed_biUnion (fun i _=>(hKc i).isClosed)
  have hVc:IsClosed V:=(Set.toFinite Iᶜ).isClosed_biUnion (fun i _=>(hKc i).isClosed)
  have hUne:U.Nonempty:=by
    obtain ⟨z,hz,hzR⟩:=hHit
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact ⟨z,mem_iUnion₂.2 ⟨i,⟨z,hi,hzR⟩,hi⟩⟩
  have hxV:R.x∈V:=((hUnion ▸ hx):R.x∈U∪V).resolve_left (fun h=>R.x_not_mem (hUr h))
  have hCov:(⋃i,K i)⊆Uᶜ∪Vᶜ:=by
    intro z hz
    by_cases h:z∈U
    · exact Or.inr (fun h'=>disjoint_left.1 hUV h h')
    · exact Or.inl h
  have hL:((⋃i,K i)∩Uᶜ).Nonempty:=⟨R.x,hx,fun h=>R.x_not_mem (hUr h)⟩
  obtain ⟨z,hz⟩:=hUne
  have hR:((⋃i,K i)∩Vᶜ).Nonempty:=⟨z,hUnion.symm ▸ Or.inl hz,fun h=>disjoint_left.1 hUV hz h⟩
  obtain ⟨w,hw,hwu,hwv⟩:=hE Uᶜ Vᶜ hUc.isOpen_compl hVc.isOpen_compl hCov hL hR
  exact (hUnion ▸ hw).elim hwu hwv

/-- Finite physical petal unions satisfy genuine attaching-sector
property, using actual shared-boundary noncut marks of the pieces.
Every selected sector is adjacent at its true physical vertex. -/
theorem actual_finite_petal_union_attached {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}[Finite ι][Nonempty ι](K:ι→Set ℂ)
    (hKc:∀i,IsCompact (K i))(hKp:∀i,IsPreconnected (K i))
    (hKG:∀i,K i⊆filledJuliaSet d c)(hAtt:∀i,AttachedAdjacent hd c (K i))
    (hE:IsPreconnected (⋃i,K i))
    (hNoncut:∀i j,i≠j→∀x∈K i∩K j,IsPreconnected (K i\{x})):
    Attached hd c (⋃i,K i):=by
  classical
  let E:=⋃i,K i
  intro z hz
  let I:RaySector hd c→Set ι:=fun R=>{i|(K i∩R.reg).Nonempty}
  let C:RaySector hd c→Prop:=fun R=>NextGap (landingAngles d hd c R.x) R.A R.B∧
    z∈R.reg∧∃i:ι,R.x∈K i∧Disjoint (K i) R.reg
  have hC:∃m:ℕ,∃R,C R∧(I R).ncard=m:=by
    let i:ι:=Classical.choice inferInstance
    obtain ⟨R,hx,hGap,hzR,hDis⟩:=hAtt i z ⟨hz.1,fun h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)⟩
    exact ⟨(I R).ncard,R,⟨hGap,hzR,i,hx,hDis⟩,rfl⟩
  let m:=Nat.find hC
  obtain ⟨R,⟨hGap,hzR,j,hxJ,hDisJ⟩,hm⟩:=Nat.find_spec hC
  have hxE:R.x∈E:=mem_iUnion.2 ⟨j,hxJ⟩
  have hNo:Disjoint E R.reg:=by
    by_contra h
    have hHit:(E∩R.reg).Nonempty:=not_disjoint_iff_nonempty_inter.1 h
    obtain ⟨i,hxI,hi⟩:=actual_union_sector_incident_petal hc K hKc hKp hKG hE R hxE hHit
    have hij:i≠j:=fun heq=>by
      obtain ⟨w,hw,hwR⟩:=hi
      exact disjoint_left.1 hDisJ (heq ▸ hw) hwR
    obtain ⟨w,hwK,hwR⟩:=hi
    have hwX:w≠R.x:=fun h=>R.x_not_mem (h ▸ hwR)
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
    have hLine:=actual_closed_pair_line hd hc hAL hBL
    have hIn:K i\{R.x}⊆R.reg:=by
      have hCut:K i\{R.x}⊆(cut hd c R.x R.A R.B)ᶜ:=by
        intro v hv hc'
        exact hv.2 (hLine.2 ▸ (show v∈filledJuliaSet d c∩cut hd c R.x R.A R.B from ⟨hKG i hv.1,hc'⟩))
      have hEq:R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ w:=connectedComponentIn_eq hwR
      rw[hEq]
      exact (hNoncut i j hij R.x ⟨hxI,hxJ⟩).subset_connectedComponentIn ⟨hwK,hwX⟩ hCut
    obtain ⟨S,hyI,hGapS,hzS,hDisS⟩:=hAtt i z ⟨hz.1,fun h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)⟩
    have hne:S.x≠R.x:=by
      intro h
      have hGapS':NextGap (landingAngles d hd c R.x) S.A S.B:=h ▸ hGapS
      have hMeet:(inside hd c R.x R.A R.B∩inside hd c R.x S.A S.B).Nonempty:=
        ⟨z,hzR,by simpa only[RaySector.reg,h] using hzS⟩
      have hEq:inside hd c R.x R.A R.B=inside hd c R.x S.A S.B:=
        actual_shared_adjacent_gap_sectors_equal hd hc hGap R.B1 hGapS' S.B1 hMeet
      have hwS:w∈S.reg:=by simpa only[RaySector.reg,h,←hEq] using hwR
      exact disjoint_left.1 hDisS hwK hwS
    have hSub:S.reg⊆R.reg:=actual_nested_characteristic_sectors hd hc R.AB R.B1 S.AB S.B1
      R.Al R.Bl S.Al S.Bl (hIn ⟨hyI,hne⟩) (fun h=>disjoint_left.1 hDisS hxI h)
    have hIS:I S⊆I R:=fun k hk=>hk.mono (inter_subset_inter_right _ hSub)
    have hStrict:I S⊂I R:=by
      refine ssubset_iff_subset_ne.mpr ⟨hIS,?_⟩
      intro heq
      have hiR:i∈I R:=⟨w,hwK,hwR⟩
      have hiS:i∈I S:=heq.symm ▸ hiR
      obtain ⟨w',hw',hwS⟩:=hiS
      exact disjoint_left.1 hDisS hw' hwS
    have hN:(I S).ncard<(I R).ncard:=ncard_lt_ncard hStrict (Set.toFinite _)
    have hMin:m≤(I S).ncard:=Nat.find_min' hC ⟨S,⟨hGapS,hzS,i,hyI,hDisS⟩,rfl⟩
    omega
  refine ⟨R,hxE,hzR,hNo,?_⟩
  have hFull:E⊆filledJuliaSet d c:=by intro w hw;obtain ⟨i,hi⟩:=mem_iUnion.1 hw;exact hKG i hi
  ext w;constructor
  · rintro ⟨hw,hwE⟩
    have h':w∈closure R.reg∩filledJuliaSet d c:=⟨hw,hFull hwE⟩
    rw[R.closed_filled hc] at h'
    exact h'.elim (fun h=>(disjoint_left.1 hNo hwE h.1).elim) id
  · intro hw;have he:w=R.x:=mem_singleton_iff.1 hw;subst w
    have h':R.x∈closure R.reg∩filledJuliaSet d c:=(R.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
    exact ⟨h'.1,hxE⟩

end GeneralMultibrot.ActualDLFinitePetalUnion
