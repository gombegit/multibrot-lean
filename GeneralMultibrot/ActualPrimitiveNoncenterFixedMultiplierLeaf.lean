/- Actual local fixed-label projector fixes the full nearby
same-multiplier leaf. The output cap is selected once before any
contradictory sequence. A finite actual multiplier-label subsequence,
positive collar and base alignment give the genuine idempotence
contradiction. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap
public import GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCap
public import GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros
public import GeneralMultibrot.ActualPrimitiveJointSelection
public import Mathlib.Order.Filter.Finite
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveFixedModelProjectorZeros GeneralMultibrot.ActualPrimitiveJointSelection
open GeneralMultibrot.ActualPrimitiveFixedTargetCommonCapInputs
open GeneralMultibrot.ActualPrimitiveUniformFixedMultiplierCap GeneralMultibrot.ActualPrimitiveFixedMultiplierLimitOnCap
open GeneralMultibrot.ActualPrimitiveWeakGreenTrap
namespace GeneralMultibrot.ActualPrimitiveNoncenterFixedMultiplierLeaf
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_noncenter_projector_fixes_multiplier_leaf
    {d p:ℕ}(hd:2≤d)(hp:0<p)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    (q₀:Tan d X)(L:Frame d (fn q₀))(hUX:closure L.U⊆X)
    (hCrit0:fn q₀ 0≠0)
    {y «λ»:ℂ}(hy:y∈multibrotSet d)(hAtt:‖«λ»‖<1)
    (mu:Tan d X→ℂ)
    {Δ ξ:ℝ}(hΔ:1≤Δ)(hξ:0<ξ)
    (hSamples:∀ᶠ q in 𝓝 q₀,mu q=«λ»→
      ∃K:Frame d (fn q),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
        ∃a:ℂ,a∈multibrotSet d∧
          (∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=«λ»)∧
        ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
          J ''fill K=filledJuliaSet d a∧
          (∀ᵐ z:ℂ,z∈fill K→DifferentiableAt ℂ J z)∧
          (∀z,greenPotential d a (J z)<ξ→z∈K.U∧J (fn q z)=criticalIter d a (J z)))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHM:H ''fill L=filledJuliaSet d y)
    {N:Set ℂ}(hN:IsOpen N)(hKN:fill L⊆N)
    (hHConj:∀z∈N,H (fn q₀ z)=criticalIter d y (H z))
    (hHAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ H z):
    ∃E>0,∀{a' a h b c e e₀:ℝ},0<a'→a'<a→a<c/(d:ℝ)→
      b<c→c/(d:ℝ)<e₀→e₀<e→e₀<b→e≤E→
      EqOn (fn q₀) (RigidityGlobalTransfer.conjugateIter d y H.symm) X→
      ∀{χ:ℂ→ℝ},(∀z,matedGreen d y H.symm z≤a'→χ z=0)→
      (∀z,matedGreen d y H.symm z∈Icc a b→χ z=1)→
      (∀z,c≤matedGreen d y H.symm z→χ z=0)→
      ∀P:Projection d y H.symm X q₀ a' a h b c e χ,
      ∀ᶠ q in 𝓝 q₀,mu q=«λ»→P.proj q=tanRestrict P.sub q:=by
  let F:Set ℂ:={a|∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=«λ»}\{0}
  have hF:F.Finite:=(finite_parameters_of_period_multiplier hd hp «λ»).subset (by intro a ha;exact ha.1)
  have hF0:0∉F:=by simp[F]
  obtain ⟨E,hE,hRoom,hUniform⟩:=actual_uniform_fixed_multiplier_physical_cap hd hF.isCompact hF0
    hN hKN H hHM hCrit0 (Δ:=Δ) hξ
  refine ⟨E,hE,?_⟩
  intro a' a h b c e e₀ ha' haa hac hbc hce₀ he₀e he₀b heE hBase χ hLow hPlateau hHigh P
  by_contra hn
  have hBad:∃ᶠ q in 𝓝 q₀,mu q=«λ»∧P.proj q≠tanRestrict P.sub q:=
    (not_eventually.1 hn).mono fun q h=>not_imp.1 h
  have hNonzero:∀ᶠ q in 𝓝 q₀,fn q 0≠0:=by
    have hT:ContinuousAt (fun q:Tan d X=>fn q 0) q₀:=
      by
        have hc:ContinuousAt (fun q:Tan d X=>(q,(0:ℂ))) q₀:=continuousAt_id.prodMk continuousAt_const
        have hcomp:=(ActualPrimitiveCenterBanachOrderRoom.actual_tan_eval_joint_at hX q₀ hX0).comp (f:=fun q:Tan d X=>(q,(0:ℂ))) hc
        exact hcomp
    exact hT.eventually_ne hCrit0
  have hNear:∀ᶠ q in 𝓝 q₀,q∈ball q₀ P.ε:=ball_mem_nhds _ P.εpos
  obtain ⟨v,hv,hvGood⟩:=exists_seq_forall_of_frequently
    (hBad.and_eventually (hSamples.and (hNonzero.and hNear)))
  have hSample(j:ℕ):∃K:Frame d (fn (v j)),K.U⊆L.U∧K.V⊆L.V∧(0:ℂ)∈fill K∧
    ∃a:ℂ,a∈multibrotSet d∧
      (∃w:ℂ,PeriodicPointOfPeriod d a w p∧cycleMultiplier d a w p=«λ»)∧
    ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
      J ''fill K=filledJuliaSet d a∧
      (∀ᵐ z:ℂ,z∈fill K→DifferentiableAt ℂ J z)∧
      (∀z,greenPotential d a (J z)<ξ→z∈K.U∧J (fn (v j) z)=criticalIter d a (J z)):=
    (hvGood j).2.1 (hvGood j).1.1
  choose K hKU hKV hK0 A hAM hMul J β hJ hJK hJ0 hMap hAE hConj using hSample
  have hAN(j:ℕ):A j≠0:=by
    intro he
    have hArg:greenPotential d (A j) (J j 0)<ξ:=by
      rw[hJ0 j,greenPotential_zero_of_mem hd (hAM j)];exact hξ
    have hMark: J j (fn (v j) 0)=A j:=by
      simpa[hJ0 j,criticalIter,zero_pow (by omega:d≠0)] using (hConj j 0 hArg).2
    exact (hvGood j).2.2.1 ((J j).injective (by rw[hMark,he,hJ0 j]))
  have hAF(j:ℕ):A j∈F:=⟨hMul j,hAN j⟩
  have hFreq:∃a₀∈F,∃ᶠ j in atTop,A j=a₀:=
    hF.frequently_exists.1 (Eventually.of_forall (fun j=>⟨A j,hAF j,rfl⟩)).frequently
  obtain ⟨a₀,haF,haFreq⟩:=hFreq
  obtain ⟨r,hr,hEq⟩:=exists_seq_forall_of_frequently haFreq
  have haM:a₀∈multibrotSet d:=(hEq 0) ▸ hAM (r 0)
  obtain ⟨w,hwP,hwMu⟩:=haF.1
  have hwAtt:‖cycleMultiplier d a₀ w p‖<1:=hwMu.symm ▸ hAtt
  obtain ⟨l,hl⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  let q(j:ℕ):Tan d X:=v (r j)
  have hq:Tendsto q l (𝓝 q₀):=(hv.comp hr).mono_left hl
  have hMap':∀j,J (r j) ''fill (K (r j))=filledJuliaSet d a₀:=fun j=>hEq j ▸ hMap (r j)
  have hConj':∀j z,greenPotential d a₀ (J (r j) z)<ξ→z∈(K (r j)).U∧
      J (r j) (fn (q j) z)=criticalIter d a₀ (J (r j) z):=by
    intro j z hz
    rw[←hEq j] at hz ⊢
    exact hConj (r j) z hz
  let C:={z:ℂ|greenPotential d y (H z)≤E}
  have hC:IsCompact C:=actual_green_closed_cap_compact hd y H E
  obtain ⟨S,γ,τ,hτ,hIQ,hI0,hIMap,hIAE,hIC,hIJ,hII,hExact⟩:=
    actual_fixed_multiplier_limit_aligns_base_hybrid_on_cap l hd hX hX0 q hq L hUX hCrit0
      haM haF.2 hy hwP hwAtt (fun j=>K (r j)) (fun j=>hKU (r j))
      hΔ (fun j=>hJ (r j)) (fun j=>hJK (r j)) (fun j=>hJ0 (r j))
      hMap' (fun j=>hAE (r j)) hξ hConj' hH hH0 hHM hN hKN hHConj hHAE
      hC hRoom (fun G hG h0 hMark hMap=>hUniform a₀ haF G hG h0 hMark hMap)
  let I(j:ℕ):ℂ≃ₜℂ:=(J (r j)).trans S
  obtain ⟨γH,hHinv,hHInvAE⟩:=actual_inverse_hybrid_AE_full_core hH hHM hHAE
  have hHinv0:H.symm 0=0:=H.injective (by rw[H.apply_symm_apply,hH0])
  have hEach(j:ℕ):∃γ':BeltramiCoeff,IsQCAnalytic (I j).symm γ'∧(I j).symm 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ (I j).symm z):=by
    obtain ⟨γ',hQc,hAE'⟩:=actual_inverse_hybrid_AE_full_core (hIQ j) (hIMap j) (hIAE j)
    exact ⟨γ',hQc,(I j).injective (by rw[(I j).apply_symm_apply,hI0 j]),hAE'⟩
  choose γ' hIq hIzero hIhy using hEach
  have hInput:∀ᶠ j in l,∀z,(I j).symm z∈ActualPrimitiveFixedLabelProjectionData.cap d y H.symm e→fn (q j) ((I j).symm z)=
      (I j).symm (criticalIter d y z):=by
    filter_upwards[hExact] with j hj z hz
    apply (I j).injective
    have hCz:(I j).symm z∈C:=hz.le.trans heE
    have he:I j (fn (q j) ((I j).symm z))=criticalIter d y (I j ((I j).symm z)):=(hj _ hCz).2
    rw [he,(I j).apply_symm_apply,(I j).apply_symm_apply]
  have hIJ' :∀z:ℂ,Tendsto (fun u:ℕ × ℂ=>((I u.1).symm).symm u.2) (l×ˢ𝓝 z) (𝓝 ((H.symm).symm z)):=by
    simpa only[Homeomorph.symm_symm] using hIJ
  obtain ⟨s,hs,hSLim,hJSeq,hInvSeq⟩:=actual_joint_select_with_eventual_condition
    (J:=fun j=>(I j).symm) (H:=H.symm) hq hII hIJ' hInput
  have hsNear(j:ℕ):q (s j)∈ball q₀ P.ε:=(hvGood (r (s j))).2.2.2
  have hFixed:=actual_genuine_same_model_projector_zeros hd hy hHinv hHinv0 ha' haa hac hbc
    hce₀ he₀e he₀b hBase hLow hPlateau hHigh P hsNear hSLim
    (fun j=>hIq (s j)) (fun j=>hIzero (s j)) (fun j=>hIhy (s j)) hJSeq hInvSeq hs
  obtain ⟨j,hj⟩:=hFixed.exists
  exact (hvGood (r (s j))).1.2 hj
end GeneralMultibrot.ActualPrimitiveNoncenterFixedMultiplierLeaf
