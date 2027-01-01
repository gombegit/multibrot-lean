/-
Actual full depth-s inverse marker palette and the deepest
physical beta window, on the same original FatBundle and
same selected expanded periodic compact Ephys. The exact
zero-bin vertex is the (s+1)-st actual fat marker. The
ordinary phase of the H4 reference at that noncut vertex
can therefore be pinned by the genuine landed comparison
ray, not by an arbitrary integer-deck translation.

Source-only recovery pending kernel verification.
-/
module
public import GeneralMultibrot.ActualDLOriginalLongMarkerWindow
public import GeneralMultibrot.ActualDLH4NativeRelativeReturnData
public import GeneralMultibrot.ActualDLOriginalFatPrefixAtSelected
public import GeneralMultibrot.ActualDLPhysicalWindowFromModel
public import GeneralMultibrot.ActualDLReferenceInflatedPhysicalMarker
public import GeneralMultibrot.ActualDLWindowMarginNineteen
public import GeneralMultibrot.ActualDLWindowClosureAlignment
public import GeneralMultibrot.ActualDLReferenceNoncutMarkerPhase
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.ActualFiniteLandingPortrait
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLPhysicalMarkerPairs GeneralMultibrot.ActualDLPhysicalWindowFromModel
open GeneralMultibrot.ActualDLNormalizedWindowGeometry GeneralMultibrot.ActualDLWindowMarginNineteen
open GeneralMultibrot.ActualDLWindowClosureAlignment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLContextPeriodicPhaseData
open GeneralMultibrot.ActualDLContextFiniteConjugacy GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4700000

theorem actual_H4_fat_model_full_inverse {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(hq:2≤q)
    {Ephys:Set ℂ}{x:ℂ}
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hBase:actualFlower N.L k⊆Ephys)(hBc:IsCompact (actualFlower N.L k))
    (hBp:IsPreconnected (actualFlower N.L k))(hBn:(actualFlower N.L k).Nonempty)
    : Ephys⊆(F.C k).K∧actualFlower N.L k⊆(F.C k).K∧
    (F.C k).H ''Ephys=((criticalIter d F.a)^[s])⁻¹'((F.C k).H ''actualFlower N.L k)∧
    MapsTo ((criticalIter d c)^[p]) (F.C k).K (F.C k).K∧
    (∀z∈(F.C k).K,(F.C k).H ((criticalIter d c)^[p] z)=criticalIter d F.a ((F.C k).H z)):=by
  classical
  let f:=criticalIter d c
  let g:=criticalIter d F.a
  let C:=F.C k
  let Fat:=F.fat k
  let B:=actualFlower N.L k
  let M:=⋃i:Fin q,g^[i.val] ''littleFill F.L.L
  let Kmod:=g^[s] ⁻¹'M
  let X:=C.K∩(f^[p*s])⁻¹'B
  have hCi:C.i=k:=(F.ctx k).2.2.2
  have hImg:C.H ''B=M:=by rw[show B=actualFlower N.L C.i by rw[hCi]];exact Fat.bushImage
  have hBK:B⊆C.K:=by
    intro z hz
    have hModel:C.H z∈M:=hImg ▸ mem_image_of_mem _ hz
    have hG:M⊆filledJuliaSet d F.a:=by
      apply iUnion_subset
      intro i w hw
      exact littleCycle_subset_filled (show 0<q by omega) F.L.L (mem_littleCycle.2 ⟨i.val,i.isLt,hw⟩)
    have hz':C.H z∈C.H ''C.K:=C.Himg.symm ▸ hG hModel
    obtain ⟨w,hw,he⟩:=hz'
    exact C.H.injective he ▸ hw
  have hMG:M⊆filledJuliaSet d F.a:=by rw [←hImg,←C.Himg];exact image_mono hBK
  have hMc:IsCompact M:=hImg ▸ hBc.image C.H.continuous
  have hMp:IsPreconnected M:=hImg ▸ hBp.image C.H C.H.continuous.continuousOn
  have hMzero:g 0=F.a:=criticalIter_zero (by omega) F.a
  have hCrit:F.a∈M:=mem_iUnion.2 ⟨⟨1,by omega⟩,0,F.L.zero,by simpa only [iterate_one] using hMzero⟩
  have hMInv:MapsTo g M M:=by
    intro z hz
    obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    rw [←iterate_succ_apply' g i.val,Nat.succ_eq_add_one]
    by_cases hi:i.val+1<q
    · exact mem_iUnion.2 ⟨⟨i.val+1,hi⟩,w,hw,rfl⟩
    · have he:i.val+1=q:=by have:=i.isLt;omega
      rw [he]
      exact mem_iUnion.2 ⟨⟨0,by omega⟩,by
        simpa only [iterate_zero,image_id] using littleFill_return_invariant F.L.L hw⟩
  have hMpre:∀t:ℕ,(g^[t])⁻¹'filledJuliaSet d F.a=filledJuliaSet d F.a:=by
    intro t
    induction t with
    | zero=>simp
    | succ t ih=>rw [iterate_succ',preimage_comp,preimage_filledJuliaSet hd,ih]
  have hKmod:Kmod⊆filledJuliaSet d F.a:=by rw [←hMpre s];exact preimage_mono hMG
  have hKmodGc:=actual_DL_compact_invariant_bush_pullback hd hMc hMp hCrit hMInv s
  obtain ⟨W₀,_,hKW,hCon⟩:=actual_context_finite_conjugacy C s
  have hCCon:∀z∈C.K,C.H (f^[p*s] z)=g^[s] (C.H z):=by
    intro z hz
    rw [iterate_mul]
    exact hCon z (hKW hz) s le_rfl
  have hXimg:C.H ''X=Kmod:=actual_H4_full_model_bush_preimage hd C.H C.Himg hBK hImg hCCon rfl
  have hXp:IsPreconnected X:=C.H.isPreconnected_image.mp (hXimg.symm ▸ hKmodGc.2)
  obtain ⟨hEK,_⟩:=actual_original_fat_pieces_in_selected F k s hE hBase (hBn.mono hBase)
  have hEX:Ephys⊆X:=fun z hz=>⟨hEK hz,connectedComponentIn_subset _ _ (hE ▸ hz)⟩
  obtain ⟨z,hz⟩:=hBn
  have hzE:z∈Ephys:=hBase hz
  have hXsub:X⊆Ephys:=by rw [hE,connectedComponentIn_eq (hE ▸ hzE)];exact hXp.subset_connectedComponentIn (hEX hzE) inter_subset_right
  have hXeq:Ephys=X:=subset_antisymm hEX hXsub
  have hEimg:C.H ''Ephys=Kmod:=hXeq ▸ hXimg
  have hFK:MapsTo (f^[p]) C.K C.K:=by
    intro z hz
    change z∈f^[C.i.val+1] ''littleFill C.P.L at hz
    obtain ⟨v,hv,rfl⟩:=hz
    refine ⟨f^[p] v,littleFill_return_invariant C.P.L hv,?_⟩
    change f^[C.i.val+1] (f^[p] v)=f^[p] (f^[C.i.val+1] v)
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  obtain ⟨_,_,hK₁,hCon₁⟩:=actual_context_finite_conjugacy C 1
  have hOne:∀z∈C.K,C.H (f^[p] z)=g (C.H z):=by
    intro z hz
    simpa only [iterate_one] using hCon₁ z (hK₁ hz) 1 le_rfl
  exact ⟨hEK,hBK,by rw [hImg];exact hEimg,hFK,hOne⟩

/-- Exact reduced d^s native return in the already selected earlier
sewn cap, from the whole Fat model inverse of the literal selected E. -/
theorem actual_H4_fat_native_return {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(hq:2≤q)
    {Ephys:Set ℂ}{x:ℂ}
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hx:x∈Ephys)
    (hBase:actualFlower N.L k⊆Ephys)
    (hEc:IsCompact Ephys)(hEp:IsConnected Ephys)(hEf:IsPreconnected Ephysᶜ)(hEn:Ephys.Nontrivial)
    (hBc:IsCompact (actualFlower N.L k))(hBp:IsConnected (actualFlower N.L k))
    (hBf:IsPreconnected (actualFlower N.L k)ᶜ)(hBn:(actualFlower N.L k).Nontrivial)
    {Y K:Set ℂ}(A:FilledEnd Y K)(hEK:Ephys⊆K)
    (D:RingCoordinates A.D (A.H ''Ephys))(C:RingCoordinates A.D (A.H ''actualFlower N.L k)):
    Nonempty (NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D C):=by
  obtain ⟨hEP,hBP,hImg,hInv,hConj⟩:=actual_H4_fat_model_full_inverse F k hq hE hBase hBc hBp.isPreconnected hBn.nonempty
  have hFx:(criticalIter d c)^[p*s] x∈actualFlower N.L k:=connectedComponentIn_subset (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x (hE ▸ hx)
  exact actual_H4_native_relative_return_data hd A hEc hEp hEf hEn hBc hBp hBf hBn
    hEK (hBase.trans hEK) hEP hBP hFx hE (F.C k).H hInv hConj hImg D C

end GeneralMultibrot.ActualALMeasuredSelection
