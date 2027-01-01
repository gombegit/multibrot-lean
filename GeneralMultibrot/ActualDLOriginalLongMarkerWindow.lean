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
open GeneralMultibrot.ActualMarkedPreimageIsolation (iterate_preimage_bounded)
open GeneralMultibrot.FatouComponentCover (criticalIter_isOpenMap)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4700000

/-- The full compact inverse bush is connected, because the
actual critical value and every one of its positive images
belong to the invariant compact bush. -/
theorem actual_DL_compact_invariant_bush_pullback {d:ℕ}(hd:2≤d){a:ℂ}{B:Set ℂ}
    (hB:IsCompact B)(hC:IsPreconnected B)(hA:a∈B)(hInv:MapsTo (criticalIter d a) B B):
    ∀s:ℕ,IsCompact (((criticalIter d a)^[s])⁻¹'B)∧IsPreconnected (((criticalIter d a)^[s])⁻¹'B):=by
  let g:=criticalIter d a
  have hg:Continuous g:=by unfold g criticalIter;fun_prop
  have hG0:g 0=a:=criticalIter_zero (by omega) a
  have hF:∀z:ℂ,g z=g 0→z=0:=by
    intro z hz
    rw [hG0] at hz
    change z^d+a=a at hz
    have h:z^d=0:=by linear_combination hz
    by_contra hn
    exact pow_ne_zero d hn h
  intro s
  induction s with
  | zero=>simpa only [iterate_zero,preimage_id] using And.intro hB hC
  | succ s ih=>
    let S:=g^[s] ⁻¹'B
    have hA':a∈S:=hInv.iterate s hA
    have hK:IsCompact (g⁻¹'S):=
      Metric.isCompact_iff_isClosed_bounded.2 ⟨ih.1.isClosed.preimage hg,by simpa only [iterate_one] using iterate_preimage_bounded hd a 1 ih.1.isBounded⟩
    have hPre:IsPreconnected (g⁻¹'S):=by
      have hc:=compact_preimage_connected_of_one_fiber hg (criticalIter_isOpenMap hd a)
        isOpen_univ ih.2 (by simpa only [univ_inter] using hK) (a:=(0:ℂ)) trivial (hG0.symm ▸ hA')
        (fun z _ hz=>hF z hz)
      simpa only [univ_inter] using hc
    simpa only [iterate_succ,preimage_comp] using And.intro hK hPre

/-- Exact chosen physical marker palette for the long branch.
Its physical sector W need only agree with the retained fat
window on Ephys. This is sufficient for EVERY terminal contact,
even if exterior sectors differ outside the selected compact. -/
structure OriginalLongWindow {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(Ephys:Set ℂ)(hD:36<d^s) where
  Base:RaySector hd c
  baseMember:Base.x∈actualFlower N.L k
  P:Fin (d^s)→RaySector hd c
  W:RaySector hd c
  pinj:Injective (fun i=>(P i).x)
  marks:∀i,(P i).x∈Ephys∧Disjoint Ephys (P i).reg∧closure (P i).reg∩Ephys={(P i).x}
  pW:∀i,(P i).x≠W.x
  Wmem:W.x∈Ephys
  material:(Ephys∩W.reg).Nonempty∧(Ephys∩W.opp.reg).Nonempty
  ordered:StrictMono (fun i=>(P i).A)
  oneTurn:∀i,(P i).A<(P ⟨0,by omega⟩).A+1
  right:(P ⟨18,by omega⟩).A<W.B
  left:W.A+1<(P ⟨d^s-18,by omega⟩).A
  power:∀i,(phaseAngle (P i).A)^(d^(p*s))=phaseAngle Base.A
  zero:(P ⟨0,by omega⟩).x=(F.C k).H.symm ((F.fat k).V (s+1)).x
  zeroNoncut:IsPreconnected (Ephys\{(P ⟨0,by omega⟩).x})
  deepest:∀z∈Ephys,z∈closure W.reg→z∈closure ((F.fat k).W (2*q+2)).S.reg

theorem actual_original_long_window {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(hq:2≤q)(hs:3*q+10≤s)
    {Ephys:Set ℂ}{x:ℂ}
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hBase:actualFlower N.L k⊆Ephys)(hBc:IsCompact (actualFlower N.L k))
    (hBp:IsPreconnected (actualFlower N.L k))(hBn:(actualFlower N.L k).Nonempty)
    (hD:36<d^s):Nonempty (OriginalLongWindow (s:=s) F k Ephys hD):=by
  classical
  let f:=criticalIter d c
  let g:=criticalIter d F.a
  let C:=F.C k
  let Fat:=F.fat k
  let B:=actualFlower N.L k
  let M:=⋃i:Fin q,g^[i.val] ''littleFill F.L.L
  let Kmod:=g^[s] ⁻¹'M
  let X:=C.K∩(f^[p*s])⁻¹'B
  let V:=Fat.V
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
    rw [←iterate_succ_apply' g i.val, Nat.succ_eq_add_one]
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
  have hα:Fat.α=C.J C.b:=Fat.αId
  have hαF:Fat.α=F.α:=by rw [hα,(F.ctx k).2.1,(F.ctx k).2.2.1,F.αeq]
  have hRet:∀t:ℕ,g^[t] (V t).x=Fat.α:=by
    intro t
    induction t with
    | zero=>simpa only [iterate_zero,id_eq] using Fat.Vzero
    | succ t ih=>rw [iterate_succ_apply,show g (V (t+1)).x=(V t).x from Fat.step t,ih]
  have hBaseAn:(V 1).A<0:=by rw [Fat.angleA 1];exact div_neg_of_neg_of_pos Fat.neg (by positivity)
  have hBaseBp:0<(V 1).B:=by rw [Fat.angleB 1];exact div_pos Fat.pos (by positivity)
  have hAlphaA:Fat.A∈landingAngles d hd F.a Fat.α:=by simpa only [V,Fat.Vzero,Fat.angleA,pow_zero,div_one] using (V 0).Al
  have hAlphaB:Fat.B∈landingAngles d hd F.a Fat.α:=by simpa only [V,Fat.Vzero,Fat.angleB,pow_zero,div_one] using (V 0).Bl
  have hMu:cycleMultiplier d F.a Fat.α 1≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans Fat.αRep).ne')
  have hAP:(phaseAngle Fat.A)^(d^q)=phaseAngle Fat.A:=periodic_anchor_forces_every_landing_phase hd F.ha.1 Fat.αPer hMu
    (by omega) (norm_phaseAngle F.modelA) (norm_phaseAngle Fat.A) (hαF.symm ▸ F.modelLevel.gap.1) hAlphaA F.modelPhaseFixed
  have hBP:(phaseAngle Fat.B)^(d^q)=phaseAngle Fat.B:=periodic_anchor_forces_every_landing_phase hd F.ha.1 Fat.αPer hMu
    (by omega) (norm_phaseAngle F.modelA) (norm_phaseAngle Fat.B) (hαF.symm ▸ F.modelLevel.gap.1) hAlphaB F.modelPhaseFixed
  have hReg:∀j:ℕ,g^[j] F.a≠(V 1).x:=by
    intro j he
    apply F.modelLevel.avoidOrbit (j+1)
    rw [iterate_succ_apply',he,Fat.step 0,Fat.Vzero,hαF]
  let t:=2*q+2
  have ht:0<t:=by dsimp[t];omega
  have hts:t≤s:=by dsimp[t];omega
  have hPG:∀l,Fat.R l⊆filledJuliaSet d F.a:=fun l z hz=>(Fat.Rwin l l le_rfl hz).2
  have hPrev:Fat.R (t-1)∩closure (V t).reg={(V t).x}:=by
    have hs:t-1+1=t:=by omega
    have h:=Fat.Rcontact (t-1)
    rw [hs] at h
    rw [←h]
    ext z
    exact ⟨fun hz=>⟨hz.1,hz.2,hPG _ hz.1⟩,fun hz=>⟨hz.1,hz.2.1⟩⟩
  have hMargin:=actual_deep_normalized_window_margin hd (by omega:0<q) hs Fat.neg Fat.pos hAP hBP
  have hR0:Fat.R 0⊆M:=by rw [Fat.Rzero];intro z hz;exact mem_iUnion.2 ⟨⟨0,by omega⟩,by simpa using hz⟩
  obtain ⟨P,hPI,hP,hPW,hWmem,hMat,hMatOpp,hOrd,hTurn,hRight,hLeft⟩:=
    actual_normalized_window_marker_geometry hd F.ha.1 (show 0<18 by norm_num) hD ht hts hMG hMInv hCrit
      (V 1) Fat.firstMem Fat.firstDisjoint hBaseAn hBaseBp hReg Fat.αFix Fat.firstNe Fat.R hR0
      (fun l=>(Fat.Rgeo l).2.2.2) hPG Fat.Rstep (V t) (hRet t) hPrev
      (fun z hz=>(Fat.Rwin t t le_rfl hz).1)
      (by simpa only [V,t,Nat.cast_ofNat,Fat.angleA] using hMargin.1)
      (by simpa only [V,t,Nat.cast_ofNat,Fat.angleB] using hMargin.2)
  have hYin:(V 2).A∈Ioo (V 1).A (V 1).B:=by
    rw [Fat.angleA,Fat.angleA,Fat.angleB]
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hd0:0<(d:ℝ):=zero_lt_one.trans hdR
    constructor
    · rw [pow_one,pow_two,←div_div]
      exact (lt_div_iff₀ hd0).2 (by rw [div_mul_cancel₀ _ hd0.ne'];exact (lt_div_iff₀ hd0).2 (by nlinarith [Fat.neg]))
    · exact (div_neg_of_neg_of_pos Fat.neg (by positivity)).trans (div_pos Fat.pos (by positivity))
  obtain ⟨Base,Q,W,hQI,hEach,hQW,hWE,hWX,hWImg,hWOpp,hWMat,hWMatOpp,hQOrd,hQTurn,hQRight,hQLeft⟩:=
    actual_physical_windows_of_normalized_geometry C (show 0<18 by norm_num) hD (V 1)
      (by rw [hRet 1,hα]) (Fat.different 1) hYin (by rw [hRet 2,hα]) (V 2).Al
      P (fun i=>⟨(hP i).1,(hP i).2.1,(hP i).2.2.1⟩) (V t) (by rw [hRet t,hα]) hPI hPW hOrd hTurn hRight hLeft
      hKmod (fun i=>⟨(hP i).2.2.2.1,(hP i).2.2.2.2.1⟩) hWmem ⟨hMat,hMatOpp⟩
  have hXX:C.K∩C.H⁻¹'Kmod=Ephys:=by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,he⟩:=hEimg.symm ▸ hz.2
      exact C.H.injective he ▸ hw
    · intro hz
      exact ⟨hEK hz,hEimg ▸ mem_image_of_mem _ hz⟩
  have hBaseMem:Base.S.x∈B:=by
    obtain ⟨w,hw,he⟩:=(show (V 1).x∈C.H ''B by rw[hImg];exact Fat.firstMem)
    exact C.H.injective (Base.xImage.trans he.symm) ▸ hw
  have hZeroModel:(P ⟨0,by omega⟩).x=(V (s+1)).x:=by
    have he:(P ⟨0,by omega⟩).A=(V (s+1)).A:=by
      rw [(hP ⟨0,by omega⟩).1,Fat.angleA,Fat.angleA]
      simp only [Fin.val_mk,Nat.cast_zero,add_zero,pow_one,pow_succ,pow_zero,one_mul,div_div]
      rw [mul_comm]
    have hL:=(P ⟨0,by omega⟩).Al
    rw [he] at hL
    exact tendsto_nhds_unique hL (V (s+1)).Al
  have hZero: (Q ⟨0,by omega⟩).x=C.H.symm (V (s+1)).x:=by
    apply C.H.injective
    rw [C.H.apply_symm_apply, (hEach ⟨0,by omega⟩).2.2.2.1,hZeroModel]
  have hαM:g^[s] Fat.α∈M:=by rw [iterate_fixed Fat.αFix];exact mem_iUnion.2 ⟨⟨0,by omega⟩,by simpa using Fat.αK⟩
  have hEP:IsPreconnected Ephys:=by rw [hE];exact isPreconnected_connectedComponentIn
  have hNC:IsPreconnected (Ephys\{(Q ⟨0,by omega⟩).x}):=by
    rw [hZero]
    exact actual_H4_model_bush_noncut_transport C.H hEP hEimg hαM (by simpa only [Fat.Vzero] using (Fat.noncut s).2)
  have hDeep:∀z∈Ephys,z∈closure W.reg→z∈closure (Fat.W t).S.reg:=by
    intro z hz hzw
    exact actual_restricted_window_closed_terminal C (V t) W (Fat.W t) hEK hKmod
      (hXX ▸ hWE) hWX (by simpa only [hXX] using hWImg) hz hzw
  exact ⟨⟨Base.S,hBaseMem,Q,W,hQI,fun l=>by
      have h:=hEach l
      rw [hXX] at h
      exact ⟨h.1,h.2.1,h.2.2.1⟩,
    hQW,hXX ▸ hWE,⟨hXX ▸ hWMat,hXX ▸ hWMatOpp⟩,hQOrd,hQTurn,hQRight,hQLeft,
    fun l=>(hEach l).2.2.2.2.2.2.1,hZero,hNC,hDeep⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
