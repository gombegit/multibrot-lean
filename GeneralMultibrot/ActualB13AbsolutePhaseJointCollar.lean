/- Choose one actual sufficiently small full-return collar around
the value little petal. Every prescribed intermediate noncritical
phase then has its exact full preimage component, obtained as the
image of that same collar by the actual injective forward shift.
No independent choices of component or branch are used. Unverified. -/
module
public import GeneralMultibrot.ActualB13InverseCollarRetained
public import GeneralMultibrot.ActualB13ProperOpenIntermediateComponent
public import GeneralMultibrot.ActualB13CompactLocalUnivalence
public import GeneralMultibrot.ActualDLAllInversePetals
public import GeneralMultibrot.ActualRawStripRelativeFiber
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLAllInversePetals
open GeneralMultibrot.ActualRawStripRelativeFiber GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_value_phase_shift_regular {d n i:ℕ}(hd:2≤d)(hi:i<n){c:ℂ}
    (L:LittleReturn d c n)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0):
    ∀z∈criticalIter d c ''littleFill L,deriv ((criticalIter d c)^[i]) z≠0:=by
  intro z hz
  obtain ⟨w,hw,rfl⟩:=hz
  intro h
  obtain ⟨j,hj,hj₀⟩:=(iterate_deriv_zero_iff hd c ((criticalIter d c) w) i).1 h
  exact hSkip w (littleFill_subset_U L hw) (j+1) (by omega) (by omega)
    (by simpa only[iterate_succ_apply] using hj₀)

theorem actual_absolute_phase_joint_collar {d n i:ℕ}(hd:2≤d)(hn:0<n)(hi:i<n)
    {c a:ℂ}(L:LittleReturn d c n)
    (hRet:(criticalIter d c)^[n] ''littleFill L=littleFill L)
    (hFillc:IsPreconnected (littleFill L))
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (ha:a∈criticalIter d c ''littleFill L)
    (hFix:(criticalIter d c)^[n] a=a)
    (hQ:IsCompact (criticalIter d c ''littleFill L))
    (hQc:IsPreconnected (criticalIter d c ''littleFill L))
    (hQf:IsPreconnected (criticalIter d c ''littleFill L)ᶜ)
    (hQn:(criticalIter d c ''littleFill L).Nontrivial)
    {X₀ Xᵢ Y₀:Set ℂ}(hX₀:IsOpen X₀)(hXᵢ:IsOpen Xᵢ)(hY₀:IsOpen Y₀)
    (hQX:criticalIter d c ''littleFill L⊆X₀)
    (hQY:criticalIter d c ''littleFill L⊆Y₀)
    (hQXi:(criticalIter d c)^[i+1] ''littleFill L⊆Xᵢ):
    let f:=criticalIter d c
    let Q:=f ''littleFill L
    let Qᵢ:=f^[i+1] ''littleFill L
    ∃A:InverseCollar d n c Q Q X₀ Y₀,
      A.U=connectedComponentIn ((f^[n])⁻¹'A.V) a∧
      InjOn (f^[i]) A.U∧
      (let Wᵢ:=f^[i] ''A.U
       IsOpen Wᵢ∧IsSimplyConnected Wᵢ∧IsBounded Wᵢ∧Qᵢ⊆Wᵢ∧Wᵢ⊆Xᵢ∧
       Wᵢ=connectedComponentIn ((f^[n-i])⁻¹'A.V) (f^[i] a)∧
       Qᵢ=Wᵢ∩(f^[n-i])⁻¹'Q):=by
  intro f Q Qᵢ
  have hF:=iterate_holo d c i
  have hInj:InjOn (f^[i]) Q:=actual_value_phase_shift_inj hd hn hi L hU hVc hVb hVf hSkip h0
  have hReg:=actual_value_phase_shift_regular hd hi L hSkip
  have hLocal:∀z∈Q,∃U:Set ℂ,IsOpen U∧z∈U∧InjOn (f^[i]) U:=by
    intro z hz
    have hStrict:HasStrictDerivAt (f^[i]) (deriv (f^[i]) z) z:=(hF.analyticAt z).hasStrictDerivAt
    have hInv:=hStrict.hasStrictFDerivAt_equiv (hReg _ hz)
    exact ⟨_,(hInv.toOpenPartialHomeomorph _).open_source,hInv.mem_toOpenPartialHomeomorph_source,
      (hInv.toOpenPartialHomeomorph _).injOn⟩
  obtain ⟨W,hWo,hQW,hWi⟩:=actual_compact_injective_neighborhood hQ hF.continuous hInj hLocal
  have hQimg:f^[i] ''Q=Qᵢ:=by dsimp[Q,Qᵢ];rw[←image_comp,←iterate_succ]
  let X:=X₀∩(f^[i])⁻¹'Xᵢ∩W
  have hX:IsOpen X:=(hX₀.inter (hXᵢ.preimage hF.continuous)).inter hWo
  have hQX':Q⊆X:=by
    intro z hz
    have hzi : f^[i] z ∈ Qᵢ := by
      rw [←hQimg]
      exact mem_image_of_mem _ hz
    exact ⟨⟨hQX hz,hQXi hzi⟩,hQW hz⟩
  have hRetQ:f^[1+n] ''littleFill L=Q:=by rw[iterate_add,image_comp,hRet,iterate_one]
  have hComp:Q=connectedComponentIn ((f^[n])⁻¹'Q) a:=by
    have H:=actual_periodic_little_phase_iterated_component hd hn L hFillc hRet n 1 a
      (by simpa only[iterate_one] using ha)
    rw[hRetQ,iterate_one] at H
    exact H
  obtain ⟨A,hA⟩:=actual_inverse_collar_exists_retained_component hd c hQ hQc hQf hQn
    (show f^[n] a∈Q by rwa[hFix]) hX hY₀
    (show connectedComponentIn ((f^[n])⁻¹'Q) a⊆X from hComp ▸ hQX') hQY
  have hKU:Q⊆A.U:=hComp.symm ▸ A.containsK
  have hExact:Q=A.U∩(f^[n])⁻¹'Q:=hComp.trans A.exactK
  let A':InverseCollar d n c Q Q X₀ Y₀:=
    ⟨A.U,A.V,A.openU,A.openV,A.boundedU,A.boundedV,A.simplyU,A.simplyV,
      A.subU.trans (inter_subset_left.trans inter_subset_left),A.subV,hKU,A.containsL,hExact,A.maps,A.proper,A.regularV⟩
  refine ⟨A',hA,hWi.mono (A.subU.trans inter_subset_right),?_⟩
  let Wᵢ:=f^[i] ''A.U
  have hWᵢo:IsOpen Wᵢ:=iterate_isOpenMap hd c i _ A.openU
  have hWᵢs:IsSimplyConnected Wᵢ:=TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn
    A.openU A.simplyU hF.differentiableOn (hWi.mono (A.subU.trans inter_subset_right))
  have hWᵢb:IsBounded Wᵢ:=(A.boundedU.isCompact_closure.image hF.continuous).isBounded.subset (image_mono subset_closure)
  have hWᵢX:Wᵢ⊆Xᵢ:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (A.subU hz).1.2
  have hfA:f^[n] a∈A.V:=A.containsL (hFix.symm ▸ ha)
  have hC:Wᵢ=connectedComponentIn ((f^[n-i])⁻¹'A.V) (f^[i] a):=by
    have hEq:(f^[n-i])∘(f^[i])=f^[n]:=by rw[←iterate_add,show n-i+i=n by omega]
    have he:=actual_proper_open_intermediate_component (Marked.iterate_proper (c:=c) hd i)
      (iterate_isOpenMap hd c i) (return_continuous d c (n-i)) A.openV
      (show f^[n-i] (f^[i] a)∈A.V by change ((f^[n-i])∘(f^[i])) a∈A.V;rw[hEq];exact hfA)
    rwa[hEq,←hA] at he
  refine ⟨hWᵢo,hWᵢs,hWᵢb,?_,hWᵢX,hC,?_⟩
  · rw[←hQimg];exact image_mono hKU
  · rw[←hQimg]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨mem_image_of_mem _ (hKU hz),?_⟩
      change f^[n-i] (f^[i] z)∈Q
      rw[←iterate_add_apply,show n-i+i=n by omega]
      exact (hExact ▸ hz).2
    · rintro _ ⟨⟨z,hz,rfl⟩,hR⟩
      change f^[n-i] (f^[i] z) ∈ Q at hR
      have H:f^[n] z∈Q:=by rwa[←iterate_add_apply,show n-i+i=n by omega] at hR
      exact mem_image_of_mem _ (hExact.symm ▸ ⟨hz,H⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
