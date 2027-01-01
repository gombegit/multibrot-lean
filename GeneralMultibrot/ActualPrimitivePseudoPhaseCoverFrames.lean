/- Degree-dependent, period-independent actual canonical phase
width comparison for the corrected near-class cycle. We compare
each phase to the critical phase by its actual finite prefix or
suffix, so the single correction support visit costs κ only once.
No product κ^p is used. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhaseWidthScale
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.CanonicalOrdinaryLiftTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoCycleDegrees GeneralMultibrot.ActualPrimitivePseudoIterateExterior
open GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives GeneralMultibrot.ActualPrimitiveSmoothCoverQR
open GeneralMultibrot.ActualPrimitiveConfinedDegrees
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.ActualPrimitiveMarkedHoleChart
open GeneralMultibrot.PrimitivePeripheralWidth GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPhaseWidthScale
namespace GeneralMultibrot.ActualPrimitivePseudoPhaseCoverFrames
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_pseudo_finite_phase_cover {d p:ℕ}[NeZero p](hd:2≤d)(hp:0<p)
    {c:ℂ}(D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{bφ:BeltramiCoeff}{q:ℂ→ℂ}{C A O:Set ℂ}
    (T:CycleData d p c φ A)(hφQC:IsQCAnalytic φ bφ)(hφ0:φ 0=0)
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hOff:∀z∉C,φ z=z){ε:ℝ}(hε:0≤ε)(hε2:ε<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOc:IsConnected O)(hOf:IsPreconnected Oᶜ)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O)(hAllFull:IsPreconnected (⋃i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A)ᶜ)
    {n:ℕ}(hn:n≤p){i j:Fin p}{m:ℕ}(hm:0<m)
    (L:LocalDegree ((criticalIter d c∘φ)^[n]) (((criticalIter d c∘φ)^[i.val]) '' A)
      (((criticalIter d c∘φ)^[j.val]) '' A) (actualPseudoValues (criticalIter d c∘φ) n) m)
    (hMap:MapsTo ((criticalIter d c∘φ)^[n]) (((criticalIter d c∘φ)^[i.val]) '' A) (((criticalIter d c∘φ)^[j.val]) '' A))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{φ' θ:Fin p→ℂ→ℂ}
    (E:∀i:Fin p,ExteriorPair (((criticalIter d c∘φ)^[i.val]) '' A) (φ' i) (θ i))
    (B:∀i:Fin p,UniversalEnd (physicalDomain O (fun j:Fin p=>((criticalIter d c∘φ)^[j.val]) '' A))
      (𝓝ˢ (((criticalIter d c∘φ)^[i.val]) '' A)) (θ i) (P (some i)) (h (some i))):
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let Y:=physicalDomain O K
    let X:=(F^[n])⁻¹'Y
    let κ:ℝ:=(1+ε)^2/(1-2*ε)
    ∃Q:ℂ→ℂ,∃k:ℝ,∃U:UniversalEnd X (𝓝ˢ (K i)) (θ i) Q k,
    (∃V∈𝓝ˢ (K i),V\K i⊆X)∧X⊆Y∧IsOpen X∧IsOpen Y∧
    (∀z∈X,∀r<n,F^[r] z≠0)∧
    (IsCoveringMap (show MapsTo (F^[n]) X Y from fun z hz=>hz).restrict)∧
    ∃e:ℤ,∃T' R J:ℂ→ℂ,(e=(m:ℤ)∨e=-(m:ℤ))∧
      ContDiffOn ℝ 1 T' (S k)∧ContDiffOn ℝ 1 R (S (h (some j)))∧
      (∀z∈S k,QR κ (fderiv ℝ T' z))∧(∀z∈S (h (some j)),QR κ (fderiv ℝ R z))∧
      MapsTo T' (S k) (S (h (some j)))∧MapsTo R (S (h (some j))) (S k)∧
      (∀z∈S k,P (some j) (T' z)=F^[n] (Q z))∧(∀z∈S (h (some j)),F^[n] (Q (R z))=P (some j) z)∧
      (∀z∈S k,R (T' z)=z)∧(∀z∈S (h (some j)),T' (R z)=z)∧
      (∀z∈S k,T' (z+1)=T' z+e)∧
      (∀η>0,∃δ>0,∀z∈S k,z.im<δ→(T' z).im<η)∧
      (∀η>0,∃δ>0,∀z∈S (h (some j)),z.im<δ→(R z).im<η)∧
      DifferentiableOn ℂ J (S k)∧MapsTo J (S k) (S (h (some i)))∧
      (∀z∈S k,P (some i) (J z)=Q z)∧(∀z∈S k,J (z+1)=J z+1)∧
      (∀η>0,∃δ>0,∀z∈S k,z.im<δ→(J z).im<η):=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let Y:=physicalDomain O K
  let X:=(F^[n])⁻¹'Y
  let κ:ℝ:=(1+ε)^2/(1-2*ε)
  have hκ:0<κ:=div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  obtain ⟨hXo,hXb,hXc,hXY,hAvoid,hNear⟩:=actual_pseudo_iterate_exterior hd T hφ0 hOo hOb hOc hOf hKO hPre hAllFull n
  have hYK:Y⊆(K i)ᶜ:=fun z hz hK=>hz.2 (mem_iUnion.2 ⟨i,hK⟩)
  obtain ⟨R,k,U,_⟩:=actual_marked_hole_chart (E i) (T.compact i) (T.full i)
    hXo hXb hXc (hXY.trans hYK) (hNear i)
  have hF:Continuous (F^[n]):=(actual_pseudo_iterate_proper (by omega:0<d) c φ n).continuous
  obtain ⟨hFc,hFd⟩:=actual_pseudo_smooth_noncritical_derivatives hd hp D hC hCE hq hφ hφ0 hOff hε hε2 hSmall n hn
  have hReg:∀z∈X,∀r<n,F^[r] z≠0:=by
    intro z hz r hr he
    have hV:F^[n] z∈actualPseudoValues F n:=by
      refine ⟨n-r,⟨by omega,by omega⟩,?_⟩
      change F^[n-r] 0=F^[n] z
      rw[←he,←iterate_add_apply,Nat.sub_add_cancel hr.le]
    exact disjoint_left.1 hAvoid hz hV
  have hY:IsOpen Y:=(hOo.sdiff (isCompact_iUnion T.compact).isClosed)
  have hCov:IsCoveringMap ((show MapsTo (F^[n]) X Y from fun z hz=>hz).restrict):=by
    apply IsCoveringMapOn.isCoveringMap_restrictPreimage
    exact (actual_pseudo_regular_cover (by omega:0<d) hφQC hφ0 n).mono
      (fun z hz hv=>disjoint_left.1 hAvoid hz hv)
  have hQR:∀z∈X,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt (F^[n]) (E:ℂ→L[ℝ]ℂ) z∧QR κ (E:ℂ→L[ℝ]ℂ):=
    fun z hz=>hFd z (hReg z hz)
  obtain ⟨e,T',R,he,Tc,Rc,TQR,RQR,Tm,Rm,Te,Re,hRT,hTR,Tp,Tlow,Rlow⟩:=
    actual_smooth_confined_degree_strips hκ U (B j) hXo hY hF hFc.contDiffOn (fun z hz=>hz) rfl hQR hCov hMap hAvoid hm L
  obtain ⟨J,Jd,Jm,Jcomm,Jp,b,b',κ',_,_,_,_,_,Jlim,_,_⟩:=actual_ordinary_marked_lift (E i) (hXY.trans hYK) hYK U (B i)
    (J:=id) differentiableOn_id hXY (O:=univ) Filter.univ_mem (fun _ _=>rfl)
  have Jlow:=actual_reflected_inverse_low (h:=h (some i)) (k:=k) (e:=1) (by norm_num)
    (by simpa using Jp) (fun x=>⟨κ' x,Jlim x⟩)
  obtain ⟨V,hVo,hKV,hVX⟩:=hNear i
  exact ⟨_,k,U,⟨V,hVo.mem_nhdsSet.2 hKV,hVX⟩,hXY,hXo,hY,hReg,hCov,e,T',R,J,he,Tc,Rc,TQR,RQR,Tm,Rm,Te,Re,hRT,hTR,Tp,
    Tlow,Rlow,Jd,Jm,Jcomm,Jp,Jlow⟩

theorem actual_pseudo_suffix_phase_cover {d p:ℕ}[NeZero p](hd:2≤d)(hp:0<p)
    {c:ℂ}(D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{bφ:BeltramiCoeff}{q:ℂ→ℂ}{C A O:Set ℂ}
    (T:CycleData d p c φ A)(hφQC:IsQCAnalytic φ bφ)(hφ0:φ 0=0)
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)
    (hOff:∀z∉C,φ z=z){ε:ℝ}(hε:0≤ε)(hε2:ε<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOc:IsConnected O)(hOf:IsPreconnected Oᶜ)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O)(hAllFull:IsPreconnected (⋃i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A)ᶜ)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{φ' θ:Fin p→ℂ→ℂ}
    (E:∀i:Fin p,ExteriorPair (((criticalIter d c∘φ)^[i.val]) '' A) (φ' i) (θ i))
    (B:∀i:Fin p,UniversalEnd (physicalDomain O (fun j:Fin p=>((criticalIter d c∘φ)^[j.val]) '' A))
      (𝓝ˢ (((criticalIter d c∘φ)^[i.val]) '' A)) (θ i) (P (some i)) (h (some i))):
    ∀i:Fin p,
    let n:=p-i.val
    let j:=phase (0:ZMod p)
    let m:=if i.val=0 then d else 1
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let Y:=physicalDomain O K
    let X:=(F^[n])⁻¹'Y
    let κ:ℝ:=(1+ε)^2/(1-2*ε)
    ∃Q:ℂ→ℂ,∃k:ℝ,∃U:UniversalEnd X (𝓝ˢ (K i)) (θ i) Q k,
    (∃V∈𝓝ˢ (K i),V\K i⊆X)∧X⊆Y∧IsOpen X∧IsOpen Y∧
    (∀z∈X,∀r<n,F^[r] z≠0)∧
    (IsCoveringMap (show MapsTo (F^[n]) X Y from fun z hz=>hz).restrict)∧
    ∃e:ℤ,∃T' R J:ℂ→ℂ,(e=(m:ℤ)∨e=-(m:ℤ))∧
      ContDiffOn ℝ 1 T' (S k)∧ContDiffOn ℝ 1 R (S (h (some j)))∧
      (∀z∈S k,QR κ (fderiv ℝ T' z))∧(∀z∈S (h (some j)),QR κ (fderiv ℝ R z))∧
      MapsTo T' (S k) (S (h (some j)))∧MapsTo R (S (h (some j))) (S k)∧
      (∀z∈S k,P (some j) (T' z)=F^[n] (Q z))∧(∀z∈S (h (some j)),F^[n] (Q (R z))=P (some j) z)∧
      (∀z∈S k,R (T' z)=z)∧(∀z∈S (h (some j)),T' (R z)=z)∧
      (∀z∈S k,T' (z+1)=T' z+e)∧
      (∀η>0,∃δ>0,∀z∈S k,z.im<δ→(T' z).im<η)∧
      (∀η>0,∃δ>0,∀z∈S (h (some j)),z.im<δ→(R z).im<η)∧
      DifferentiableOn ℂ J (S k)∧MapsTo J (S k) (S (h (some i)))∧
      (∀z∈S k,P (some i) (J z)=Q z)∧(∀z∈S k,J (z+1)=J z+1)∧
      (∀η>0,∃δ>0,∀z∈S k,z.im<δ→(J z).im<η) :=by
  intro i
  let n:=p-i.val
  let j:Fin p:=phase (0:ZMod p)
  let m:=if i.val=0 then d else 1
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  have hiEq:periodPhase p i.val=i:=actual_periodPhase_val i
  have hpEq:periodPhase p p=j:=by simp[periodPhase,j]
  have hzEq:periodPhase p 0=j:=actual_periodPhase_zero
  have hN:i.val+n=p:=Nat.add_sub_of_le i.isLt.le
  have hMap:MapsTo (F^[n]) (K i) (K j):=by
    have hM:=actual_pseudo_cyclic_iterate_map T i.val n
    simpa only[cyclicCore,hiEq,hN,hpEq] using hM
  have hm:0<m:=by dsimp[m];split_ifs <;> omega
  have hD:Nonempty (LocalDegree (F^[n]) (K i) (K j) (actualPseudoValues F n) m):=by
    by_cases hi:i.val=0
    · have hiJ:i=j:=by
        apply Fin.ext
        rw[hi,show j.val=0 by simp[j,GeneralMultibrot.ActualPrimitiveCycleIndex.phase_val]]
      have hn:n=p:=by simp[n,hi]
      obtain ⟨L⟩:=actual_pseudo_critical_start_degree T hd hφ0 p hp le_rfl
      unfold cyclicCore at L
      rw[hzEq,hpEq] at L
      have hmD:m=d:=by simp[m,hi]
      rw[hmD,hn,hiJ]
      exact ⟨L⟩
    · obtain ⟨L⟩:=actual_pseudo_regular_suffix_degree T hd hφ0 i.val n (by omega) hN.le
      unfold cyclicCore at L
      rw[hiEq,hN,hpEq] at L
      simpa[m,hi] using (show Nonempty (LocalDegree (F^[n]) (K i) (K j) (actualPseudoValues F n) 1) from ⟨L⟩)
  obtain ⟨L⟩:=hD
  exact actual_pseudo_finite_phase_cover hd hp D T hφQC hφ0 hC hCE hq hφ hOff hε hε2 hSmall
    hOo hOb hOc hOf hKO hPre hAllFull (Nat.sub_le p _) hm L hMap E B

end GeneralMultibrot.ActualPrimitivePseudoPhaseCoverFrames
