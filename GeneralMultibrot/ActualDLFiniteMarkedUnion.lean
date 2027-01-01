/-
Finite connected true petal unions retaining an eventual physical
divider mark at every outside attachment, by the already verified
strict minimal-hit sector proof.
-/
module
public import GeneralMultibrot.ActualDLIteratedAttachment
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFinitePetalUnion
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLIteratedAttachment
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.CutTopology
namespace GeneralMultibrot.ActualDLFiniteMarkedUnion
set_option maxHeartbeats 2000000
/-- Finite physical petal unions satisfy genuine attaching-sector
property, using actual shared-boundary noncut marks of the pieces.
Every selected sector is adjacent at its true physical vertex. -/
theorem actual_finite_petal_union_attached_marked {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {a:ℂ}{ι:Type*}[Finite ι][Nonempty ι](K:ι→Set ℂ)
    (hKc:∀i,IsCompact (K i))(hKp:∀i,IsPreconnected (K i))
    (hKG:∀i,K i⊆filledJuliaSet d c)(hAtt:∀i,AttachedMarkedAdjacent hd c a (K i))
    (hE:IsPreconnected (⋃i,K i))
    (hNoncut:∀i j,i≠j→∀x∈K i∩K j,IsPreconnected (K i\{x})):
    AttachedMarked hd c a (⋃i,K i):=by
  classical
  let E:=⋃i,K i
  intro z hz
  let I:RaySector hd c→Set ι:=fun R=>{i|(K i∩R.reg).Nonempty}
  let C:RaySector hd c→Prop:=fun R=>NextGap (landingAngles d hd c R.x) R.A R.B∧
    z∈R.reg∧(∃m:ℕ,(criticalIter d c)^[m] R.x=a)∧∃i:ι,R.x∈K i∧Disjoint (K i) R.reg
  have hC:∃m:ℕ,∃R,C R∧(I R).ncard=m:=by
    let i:ι:=Classical.choice inferInstance
    obtain ⟨R,hx,hMark,hGap,hzR,hDis⟩:=hAtt i z ⟨hz.1,fun h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)⟩
    exact ⟨(I R).ncard,R,⟨hGap,hzR,hMark,i,hx,hDis⟩,rfl⟩
  let m:=Nat.find hC
  obtain ⟨R,⟨hGap,hzR,hMark,j,hxJ,hDisJ⟩,hm⟩:=Nat.find_spec hC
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
    obtain ⟨S,hyI,hMarkS,hGapS,hzS,hDisS⟩:=hAtt i z ⟨hz.1,fun h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)⟩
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
    have hMin:m≤(I S).ncard:=Nat.find_min' hC ⟨S,⟨hGapS,hzS,hMarkS,i,hyI,hDisS⟩,rfl⟩
    omega
  refine ⟨R,hxE,hMark,hzR,hNo,?_⟩
  have hFull:E⊆filledJuliaSet d c:=by intro w hw;obtain ⟨i,hi⟩:=mem_iUnion.1 hw;exact hKG i hi
  ext w;constructor
  · rintro ⟨hw,hwE⟩
    have h':w∈closure R.reg∩filledJuliaSet d c:=⟨hw,hFull hwE⟩
    rw[R.closed_filled hc] at h'
    exact h'.elim (fun h=>(disjoint_left.1 hNo hwE h.1).elim) id
  · intro hw;have he:w=R.x:=mem_singleton_iff.1 hw;subst w
    have h':R.x∈closure R.reg∩filledJuliaSet d c:=(R.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
    exact ⟨h'.1,hxE⟩


end GeneralMultibrot.ActualDLFiniteMarkedUnion
