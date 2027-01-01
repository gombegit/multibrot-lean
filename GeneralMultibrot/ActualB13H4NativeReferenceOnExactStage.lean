/- Complete native reference and local return calibration on the
literal selected LagReady and exact native stage.  The rings,
same Jg and reference labels are chosen ONCE before any raw zero
decision and carried into both possible record branches. -/
module
public import GeneralMultibrot.ActualB13H4NativeStageExactLagSpecific
public import GeneralMultibrot.ActualB13H4LagReady
public import GeneralMultibrot.ActualB13H4LagFatPairFromExactStage
public import GeneralMultibrot.ActualB13H4SelectedCommonAmbientFromStage
public import GeneralMultibrot.ActualDLH4ProjectedNativeRingPacket
public import GeneralMultibrot.ActualDLH4NativeCanonicalSmallCollar
public import GeneralMultibrot.ActualDLH4FixedFatProjectedReferenceContact
public import GeneralMultibrot.ActualDLH4ReferencePinning
public import GeneralMultibrot.ActualB13H4ExactNamedContactReindex
public import GeneralMultibrot.ActualDLH4FatSelectedAttachmentRegions
public import GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks (coarseDomain)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false
set_option maxHeartbeats 6500000
local notation "Ipar"=>Ioo (0:ℝ) 1

private theorem actual_H4_reindex_native_time
    {d t t' e:ℕ}{c:ℂ}{Y K E B:Set ℂ}(A:FilledEnd Y K)
    {D:RingCoordinates A.D (A.H ''E)}{C:RingCoordinates A.D (A.H ''B)}
    (N:NativeReturnData (d:=d) (t:=t) (e:=e) (c:=c) A D C)(ht:t=t'):
    ∃N':NativeReturnData (d:=d) (t:=t') (e:=e) (c:=c) A D C,N'.ν=N.ν:=by
  cases ht
  exact ⟨N,rfl⟩

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R)
variable (Droot:ActualH4FatRootData Sel F)
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Ls:ActualH4LagSpecific Sel s ht Tst Gap)
    (St:ActualH4NativeStageExact Sel s ht Tst Gap Ls)
    (Pair:ActualH4LagFatPair Sel s ht Tst Gap Ls F Droot)
    (Common:ActualH4TargetCommon Sel)
    (Tar:ActualH4LagTarget Sel F Droot s ht Tst Gap Ls Pair Common)
    (Ready:ActualH4LagReady Sel F Droot s ht Tst Gap Ls Pair Common Tar)
local notation "Gp" => X.G (j+i)
local notation "Gn" => X.G (j+i+1)
local notation "Ga" => X.G (j+i+2)
local notation "A" => St.Aprev
local notation "Bbase" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALMeasuredSelection.StageCyclicData.R Gn)) St.phase
local notation "Ephys" => Tst.S.P.D Ls.lo
local notation "Bt" => Sel.A.time.A (s*p)
local notation "B₀" => Sel.A.time.A 0
local notation "knear" => Sel.selection.selected.Ref.ref.Dmod.arc.e
local notation "Kb" => relativeCoarsePhysical Sel.A Sel.Rel
local notation "P₀" => Tst.S.S.P
local notation "h₀" => Tst.S.S.h
local notation "Q₀" => Sel.Rel.marked.B.S.P
local notation "k₀" => Sel.Rel.marked.B.S.h
local notation "b₀" => Sel.selection.a k

structure ActualH4NativeReferenceExact where
  V:Set ℂ
  Vcap:St.B⊆V
  Vtarget:(X.G j).Y {z:ℂ|greenPotential d c z<1} 0⊆V
  Ao:RingCoordinates V Bbase
  Do:RingCoordinates V Ephys
  RA:ReflectedOrdinaryEnd St.old.theta St.old.P St.old.h
  RD:ReflectedOrdinaryEnd St.new.theta St.new.P St.new.h
  RAo:ReflectedOrdinaryEnd Ao.theta Ao.P Ao.h
  Rsrc:ReflectedOrdinaryEnd St.retNative.source.theta St.retNative.source.P St.retNative.source.h
  Rtgt:ReflectedOrdinaryEnd St.retNative.target.theta St.retNative.target.P St.retNative.target.h
  Es:EndTransport St.old.P Ao.P (A).Q St.old.h Ao.h
  Et:EndTransport St.new.P Do.P (A).Q St.new.h Do.h
  Eg:EndTransport (Q₀ (b₀).e) Ao.P (B₀).Q (k₀ (b₀).e) Ao.h
  Ep:EndTransport (P₀ Ls.a.e) Do.P (Bt).Q (h₀ Ls.a.e) Do.h
  Jn:ℂ→ℂ
  ℒ:ℂ→ℂ
  Jnd:DifferentiableOn ℂ Jn (CanonicalQuadCore.S St.new.h)
  Jnm:MapsTo Jn (CanonicalQuadCore.S St.new.h) (CanonicalQuadCore.S St.old.h)
  Jni:InjOn Jn (CanonicalQuadCore.S St.new.h)
  Jne:∀z∈CanonicalQuadCore.S St.new.h,St.old.P (Jn z)=St.new.P z
  Jnp:∀z∈CanonicalQuadCore.S St.new.h,Jn (z+1)=Jn z+1
  JnIm:Jn '' CanonicalQuadCore.S St.new.h=CanonicalQuadCore.S St.old.h∩(St.old.P ⁻¹'((A).H ''Ephys))ᶜ
  square₀:∀z∈CanonicalQuadCore.S (h₀ Ls.a.e),Eg.T (Ready.Jg z)=ℒ (Ep.T z)
  square₁:∀z∈CanonicalQuadCore.S St.new.h,Es.T (Jn z)=ℒ (Et.T z)
  xRef:ℝ
  ηRef:ℝ
  wRef:ℂ
  gRef:ℝ→ℂ
  ξRef:ℝ→ℂ
  oldRef:Es.k xRef=Eg.k (Tar.ζ.path 0).re
  newRef:Et.k ηRef=Ep.k (Ready.π.path 0).re
  refOcc:MixedContactLabel (T:=(A).H ''Ephys) St.old RA xRef wRef
  refWS:wRef∈CanonicalQuadCore.S St.old.h
  refGc:ContinuousOn gRef (Icc 0 1)
  refG0:gRef 0=wRef
  refPair:∀r∈Ipar,ξRef r∈CanonicalQuadCore.S St.new.h∧gRef r=Jn (ξRef r)
  refContact:ContactWitness St.old.h St.new.h Jn xRef (gRef 0)
  refLimit:Tendsto ξRef (𝓝[>] (0:ℝ)) (𝓝 (ηRef:ℂ))
  Γref:Path ((F.C St.phase).H.symm ((F.fat St.phase).V (s+1)).x) ((F.C St.phase).H.symm F.β)
  Γeq:∀r:I,Γref r=Pair.near.Γ r
  Γout:∀r:I,0<r→Γref r∈Ephysᶜ
  Γinj:InjOn Γref (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)
  Γordinary:Tendsto (St.new.theta∘(A).H∘Γref.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase ηRef))
  refPin:Ls.Cnear.b (Ready.π.path 0).re=(Tar.ζ.path 0).re
  shift:ℤ
  nativeCompare:∀v η:ℝ,Ep.k v=Et.k η→Eg.k (Ls.Cnear.b v)=Es.k (St.retNative.ν η)+shift
  regions:∀z∈((A).H ''Ephys)\((A).H ''Bbase),
    ∃D:PhysicalAttachment ((A).H ''Ephys) ((A).H ''Bbase) ((A).D\(A).H ''Bbase),z∈D.B
  coarseDomain:physicalDomain (B₀).D (fun idx=>(B₀).H ''Kb idx)⊆(B₀).D\(B₀).H ''Bbase
  fineDomain:actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S⊆(Bt).D\(Bt).H ''Ephys
  fineFilter:physicalF (Bt).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S) Ls.a.e=𝓝ˢ ((Bt).H ''Ephys)
  targetDisjoint:Disjoint ((X.G j).Y {z:ℂ|greenPotential d c z<1} 0) ((X.G j).K 0)

theorem actual_H4_native_reference_on_exact_stage
    (hc:c∈RepellingInfinite d)(hs:0<s)
    (hMat:Pair.near.mat⊆(A).V):
    Nonempty (ActualH4NativeReferenceExact Sel F Droot s ht Tst Gap Ls St Pair Common Tar Ready):=by
  classical
  have hPh:Droot.near=St.phase:=Fin.ext (Droot.nearIndex.trans St.phaseExact.symm)
  have hB:Ephys⊆St.B:=St.fineIn
  have hBase:Bbase⊆Ephys:=St.baseEq ▸ St.baseIn
  obtain ⟨hYR,hYT,hYA,V,hYRV,hKRV,hYTV,hKTV,hYAV,hKAV,⟨Ao₀⟩,⟨Do⟩,⟨Told₀⟩,⟨Rnew⟩⟩:=
    actual_H4_selected_common_ambient_from_stage Sel hc s Tst.S knear Ls.lo St.parent A St.fineIn
  let Ao:RingCoordinates V Bbase:=h4ReindexRing rfl St.baseEq Ao₀
  let Told:RingCoordinates (B₀).D ((B₀).H ''Bbase):=h4ReindexRing rfl (congrArg (Set.image (B₀).H) St.baseEq) Told₀
  have hBKT:Bbase⊆(X.G j).K 0:=St.baseEq ▸ Sel.Rel.marked.coarseSub knear
  have hER:Ephys⊆(X.G j).K (s*p):=Tst.S.P.sub Ls.lo
  have hY₀:physicalDomain (B₀).D (fun r=>(B₀).H ''Kb r)⊆(B₀).D\(B₀).H ''Bbase:=by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro h
    exact hz.2 (mem_iUnion.2 ⟨knear,St.baseEq.symm ▸ h⟩)
  have hY₁:actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S⊆(Bt).D\(Bt).H ''Ephys:=by
    intro z hz
    exact ⟨hz.1,fun he=>hz.2 (mem_iUnion.2 ⟨Ls.lo,he⟩)⟩
  let U₀:UniversalEnd (physicalDomain (B₀).D (fun r=>(B₀).H ''Kb r)) (𝓝ˢ ((B₀).H ''Bbase))
      (Sel.Rel.marked.B.S.θ knear) (Q₀ (b₀).e) (k₀ (b₀).e):=by
    rw [(R).selected.Ref.near,←St.baseEq]
    exact Sel.Rel.marked.B.S.Uend knear
  let U₁:UniversalEnd (actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S) (𝓝ˢ ((Bt).H ''Ephys))
      (Tst.S.S.θ Ls.lo) (P₀ Ls.a.e) (h₀ Ls.a.e):=by
    rw [Ls.ae]
    exact Tst.S.S.Uend Ls.lo
  obtain ⟨Es,Et,Eg,Ep,Jn,ℒ,Jnd,Jnm,Jni,Jne,Jnp,JnIm,hSq₀,hSq₁⟩:=
    actual_H4_projected_native_ring_packet Bt B₀ A (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _))
      hYR hYT hYA hER hBKT hB hBase hYRV hKRV hYTV hKTV hYAV hKAV Ao Do St.old St.new
      Told Rnew ((Gn).nontrivial St.phase).nonempty U₀ U₁ hY₀ hY₁ Ready.JgD Ready.JgM Ready.JgProj
  have reflected {D K : Set ℂ} (C : RingCoordinates D K) :
      Nonempty (ReflectedOrdinaryEnd C.theta C.P C.h) :=
    actual_ordinary_reflected_log (Y:=D \ K) C.exteriorPair (fun _ hz=>hz.2) C.chart
  obtain ⟨RA⟩:=reflected St.old
  obtain ⟨RD⟩:=reflected St.new
  obtain ⟨RAo⟩:=reflected Ao
  obtain ⟨Rsrc⟩:=reflected St.retNative.source
  obtain ⟨Rtgt⟩:=reflected St.retNative.target
  let Γ:Path ((F.C St.phase).H.symm ((F.fat St.phase).V (s+1)).x) ((F.C St.phase).H.symm F.β):=
    Pair.near.Γ.cast (by rw [hPh]) (by rw [hPh])
  let Λ:Path ((F.C St.phase).H.symm ((F.fat St.phase).V 1).x) ((F.C St.phase).H.symm F.β):=
    Pair.near.Λ.cast (by rw [hPh]) (by rw [hPh])
  have hΓeq:∀r:I,Γ r=Pair.near.Γ r:=fun _=>rfl
  have hΛeq:∀r:I,Λ r=Pair.near.Λ r:=fun _=>rfl
  have hΓ:∀r:I,0<r→Γ r∈(F.C St.phase).H.symm '' ((F.fat St.phase).V 1).reg∩(A).V:=by
    intro r hr
    rw [hΓeq,←hPh]
    exact ⟨Pair.near.Γreg r hr,hMat (Pair.near.matPath r hr).1⟩
  have hΛ:∀r:I,0<r→Λ r∈(F.C St.phase).H.symm '' ((F.fat St.phase).V 1).reg∩(A).V:=by
    intro r hr
    rw [hΛeq,←hPh]
    exact ⟨Pair.near.Λreg r hr,hMat (Pair.near.matPath r hr).2⟩
  have hΓE:∀r:I,0<r→Γ r∈Ephysᶜ:=by
    intro r hr he
    have h:=Pair.near.source r hr
    rw [Pair.near.Γsew,←hΓeq] at h
    exact h.2 (mem_iUnion.2 ⟨Ls.lo,mem_image_of_mem _ he⟩)
  have hΓinj:InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
    intro r hr r' hr' he
    exact Pair.near.Γinj hr hr' (by simpa only [←hΓeq] using he)
  have hπ:∀r:I,0<r→(Bt).Q (P₀ Ls.a.e (Ready.π.path (H4half r)))=Γ r:=by
    intro r hr
    rw [Ready.πNear r hr,Pair.near.Γsew,hΓeq]
    exact (Bt).QH (Pair.near.matInT (Pair.near.matPath r hr).1)
  have hζ:∀r:I,0<r→(B₀).Q (Q₀ (b₀).e (Tar.ζ.path (H4half r)))=Λ r:=by
    intro r hr
    rw [Tar.nearTrace r hr,Pair.near.Λsew,hΛeq]
    exact (B₀).QH (Pair.near.matIn0 (Pair.near.matPath r hr).2)
  have hPin:Ready.Jg (Ready.π.path (H4half 1))=Tar.ζ.path (H4half 1):=
    Ready.JgCenter.trans (Ready.πRet (H4half 1) (H4half_inner 1 zero_lt_one))
  have hReturn:∀z∈CanonicalQuadCore.S (h₀ Ls.a.e),(B₀).Q (Q₀ (b₀).e (Ready.Jg z))=(Bt).Q (P₀ Ls.a.e z):=by
    intro z hz
    rw [Ready.JgProj _ hz]
    exact (Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)).rel _ ((Tst.S.S.S.af Ls.a.e).maps hz).1
  have hq:2≤T.q (j+i+2):=(T.stage (j+i+2)).S.q_ge
  obtain ⟨xRef,ηRef,wRef,gRef,ξRef,hOld,hNew,hW,hS,hOcc,hGc,hG0,hPair,hCon,hLim,hOrd⟩:=
    actual_H4_fixed_fat_projected_reference_contact F St.phase hq hs A St.fineEq hBase hB
      ((Gn).compact St.phase) ((Gn).conn St.phase) ((Gn).nontrivial St.phase).nonempty St.fineCompact St.fineConn
      Γ Λ hΓ hΛ (fun r hr=>hΓE r hr.1) Tst.S.S.S Sel.Rel.marked.B.S.S Ls.a b₀
      St.old St.new RA RD Ao Do Es Et Eg Ep Jnd Jnm Jne Jnp Ready.JgD Ready.JgM hReturn hSq₀ hSq₁
      Tar.ζ Ready.π hπ hζ hPin
  have hRefPin:=actual_H4_reference_mark_pinned Tst.S.S.S Sel.Rel.marked.B.S.S Ls.a b₀ Ls.Cnear Ls.Cfar Ls.square Ready.π Tar.ζ
    (fun r hr=>by rw [←Ready.πRet r hr,Ls.Cnear.phys _ (Ready.π.interior r hr)])
  obtain ⟨W,hWo,hWE,hWR,hWA,⟨Small⟩,hSmall⟩:=actual_H4_native_canonical_small_collar
    Bt A Tst.S.P.D Ls.lo Tst.S.P.compact St.fineConn (Tst.S.P.full Ls.lo)
    (Tst.S.P.nontrivial Ls.lo) Tst.S.P.disjoint hER hB
  have hTime:towerPeriod 1 T.q (j+i+2)*s=towerPeriod 1 T.q (j+1)*(s*p):=by
    rw [actual_DL_relative_absolute_period Sel.A Sel.Rel];ring
  obtain ⟨N',hN'⟩:=actual_H4_reindex_native_time A St.retNative hTime
  obtain ⟨shift,hShift⟩:=actual_H4_native_canonical_real_comparison Bt B₀ A Tst.S.R St.new St.old N'
    Do Ao U₁ Ls.Cnear Ep Et Eg Es hWo hWE hWR hWA Small hSmall
  have hComp:∀v η:ℝ,Ep.k v=Et.k η→Eg.k (Ls.Cnear.b v)=Es.k (St.retNative.ν η)+shift:=by
    simpa [hN'] using hShift
  obtain ⟨_,_,hRegions⟩:=actual_H4_fat_selected_attachment_regions hc.1 F St.phase (lt_of_lt_of_le (by decide : 0<2) hq) A hB St.fineEq
    hBase St.fineCompact St.fineConn ((Gn).compact St.phase) ((Gn).conn St.phase) ((Gn).global St.phase)
  have hN:physicalF (Bt).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S) Ls.a.e=𝓝ˢ ((Bt).H ''Ephys):=by
    rw[Ls.ae];exact St.fineFilter
  exact ⟨⟨V,hKAV,hYTV,Ao,Do,RA,RD,RAo,Rsrc,Rtgt,Es,Et,Eg,Ep,Jn,ℒ,Jnd,Jnm,Jni,Jne,Jnp,JnIm,
    hSq₀,hSq₁,xRef,ηRef,wRef,gRef,ξRef,hOld,hNew,hOcc,hS,hGc,hG0,hPair,hCon,hLim,
    Γ,hΓeq,hΓE,hΓinj,hOrd,hRefPin,shift,hComp,hRegions,hY₀,hY₁,hN,hYT⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
