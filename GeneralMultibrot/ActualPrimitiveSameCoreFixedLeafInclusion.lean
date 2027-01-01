/- Actual one-way local same-label inclusion on a COMMON operating
Banach slice. The two marked base charts must have the SAME physical
filled core and return on an actual common neighborhood. A strict
physical nesting of output caps permits direct transport of the
first own-label chart to the second and true fixed-label idempotence.
No inclusion of local scalar zero sets is assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameCoreCrossChartTransport
public import GeneralMultibrot.ActualPrimitiveFixedLabelIdempotenceLocalCapData
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveSameCoreCrossChartTransport GeneralMultibrot.ActualPrimitiveFixedLabelIdempotenceLocalCapData
namespace GeneralMultibrot.ActualPrimitiveSameCoreFixedLeafInclusion
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_same_core_fixed_leaf_inclusion
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hAE₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hAE₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    (hCore:H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y)
    {X U V O:Set ℂ}(hUX:U⊆X)(hVX:V⊆X)(hO:IsOpen O)
    {q₀:Tan d X}
    (hBase:EqOn (conjugateIter d y H₁) (conjugateIter d y H₂) O)
    (hBase₂:EqOn (fn (tanRestrict hVX q₀)) (conjugateIter d y H₂) V)
    {a₁' a₁ h₁ b₁ c₁ E₁:ℝ}{χ₁:ℂ→ℝ}
    (P₁:Projection d y H₁ U (tanRestrict hUX q₀) a₁' a₁ h₁ b₁ c₁ E₁ χ₁)
    {a' a h b c e E:ℝ}(ha':0<a')(haa:a'<a)(hac:a<c/(d:ℝ))
    (hbc:b<c)(hce:c/(d:ℝ)<e)(heE:e<E)(heb:e<b)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H₂ z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H₂ z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H₂ z→χ z=0)
    (P₂:Projection d y H₂ V (tanRestrict hVX q₀) a' a h b c E χ)
    (hWO:closure (cap d y H₂ E)⊆O)(hWW:cap d y H₂ E⊆cap d y H₁ E₁):
    ∀ᶠ q in 𝓝 q₀,
      P₁.proj (tanRestrict hUX q)=tanRestrict P₁.sub (tanRestrict hUX q)→
      P₂.proj (tanRestrict hVX q)=tanRestrict P₂.sub (tanRestrict hVX q):=by
  let ρ:=tanRestrict (d:=d) hUX
  let σ:=tanRestrict (d:=d) hVX
  let p₁:=ρ q₀
  let p₂:=σ q₀
  let W₁:=cap d y H₁ E₁
  let W₂:=cap d y H₂ E
  have hE:0<E:=by
    have hc:0<c:=(div_pos_iff_of_pos_right (show 0<(d:ℝ) by positivity)).1
      (ha'.trans (haa.trans hac))
    exact (div_pos hc (by positivity)).trans (hce.trans heE)
  have hW₂:IsCompact (closure W₂):=(actual_mated_open_cap hd hy H₂ hE).2.2.2.1
  by_contra hn
  have hFreq:∃ᶠ q in 𝓝 q₀,
      P₁.proj (ρ q)=tanRestrict P₁.sub (ρ q)∧
      P₂.proj (σ q)≠tanRestrict P₂.sub (σ q):=by
    simpa only[ρ,σ,not_imp] using (not_eventually.1 hn)
  have hBalls:∀ᶠ q in 𝓝 q₀,ρ q∈ball p₁ P₁.ε∧σ q∈ball p₂ P₂.ε:=
    (ρ.continuous.continuousAt.tendsto.eventually_mem (ball_mem_nhds _ P₁.εpos)).and
      (σ.continuous.continuousAt.tendsto.eventually_mem (ball_mem_nhds _ P₂.εpos))
  obtain ⟨q,hq,hEach⟩:=exists_seq_forall_of_frequently (hFreq.and_eventually hBalls)
  let q₁(j:ℕ):=ρ (q j)
  let q₂(j:ℕ):=σ (q j)
  have hq₁:∀j,q₁ j∈ball p₁ P₁.ε:=fun j=>(hEach j).2.1
  have hq₂:∀j,q₂ j∈ball p₂ P₂.ε:=fun j=>(hEach j).2.2
  have hq₁T:Tendsto q₁ atTop (𝓝 p₁):=ρ.continuous.continuousAt.tendsto.comp hq
  have hq₂T:Tendsto q₂ atTop (𝓝 p₂):=σ.continuous.continuousAt.tendsto.comp hq
  obtain ⟨_,_,_,hJ₁,hJ₁I⟩:=P₁.seq q₁ hq₁ hq₁T
  have hRet₁:∀j z,P₁.J (q₁ j) z∈W₁→
      fn (q j) (P₁.J (q₁ j) z)=P₁.J (q₁ j) (criticalIter d y z):=by
    intro j z hz
    rw[←fn_tanRestrict_eq hUX (q j) (subset_closure (P₁.sub hz)),
      ←fn_tanRestrict_eq P₁.sub (q₁ j) (subset_closure hz),
      ←(hEach j).1.1,P₁.ret _ (hq₁ j) _ (subset_closure hz),(P₁.J (q₁ j)).symm_apply_apply]
  obtain ⟨I,βI,hIQ,hI0,hIAE,hIJ,hII,hRet₂⟩:=actual_same_core_cross_chart_transport
    hH₁ hH₂ hH₁0 hH₂0 hAE₁ hAE₂ hCore hO hW₂ hWO hWW hBase
    (fun j=>P₁.Jqc _ (hq₁ j)) (fun j=>P₁.Jzero _ (hq₁ j))
    (fun j=>P₁.hybrid _ (hq₁ j)) hJ₁ hJ₁I hRet₁
  obtain ⟨N,hN⟩:=eventually_atTop.1 hRet₂
  let η(j:ℕ):ℕ:=j+N
  have hη:StrictMono η:=fun j k hjk=>by dsimp[η];omega
  let p(j:ℕ):=q₂ (η j)
  have hp:∀j,p j∈ball p₂ P₂.ε:=fun j=>hq₂ (η j)
  have hpT:Tendsto p atTop (𝓝 p₂):=hq₂T.comp hη.tendsto_atTop
  obtain ⟨_,hΦ,hΦI,hJ₀,hJ₀I⟩:=P₂.seq p hp hpT
  have hI'J:∀z,Joint (fun j=>⇑(I (η j))) H₂ z:=fun z=>
    (hIJ z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hI'I:∀z,Joint (fun j=>⇑((I (η j)).symm)) H₂.symm z:=fun z=>
    (hII z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hIConj:∀j z,I (η j) z∈W₂→fn (p j) (I (η j) z)=I (η j) (criticalIter d y z):=by
    intro j z hz
    rw[show fn (p j) (I (η j) z)=fn (q (η j)) (I (η j) z) from
      fn_tanRestrict_eq hVX _ (subset_closure (P₂.sub hz))]
    exact hN (η j) (by dsimp[η];omega) z hz
  have hRetP:∀j z,P₂.J (p j) z∈W₂→fn (P₂.proj (p j)) (P₂.J (p j) z)=
      P₂.J (p j) (criticalIter d y z):=by
    intro j z hz
    rw[P₂.ret _ (hp j) _ (subset_closure hz),(P₂.J (p j)).symm_apply_apply]
  have hFixed:=actual_fixed_label_idempotence_local_cap_data hd hy hH₂ hH₂0 ha' haa hac hbc hce heE heb
    P₂.sub hBase₂ (fun j=>P₂.Φqc _ (hp j)) (fun j=>P₂.Jqc _ (hp j))
    (fun j=>hIQ (η j)) (fun j=>P₂.Jzero _ (hp j)) (fun j=>hI0 (η j))
    (fun j=>P₂.hybrid _ (hp j)) (fun j=>hIAE (η j)) hJ₀ hI'I hI'J hΦ
    (fun j z hz=>(P₂.matching _ (hp j) z hz).2.1) (fun j=>P₂.Φeq _ (hp j))
    hLow hPlateau hHigh (fun j=>P₂.Leq _ (hp j)) (fun j=>P₂.Lhol _ (hp j))
    hRetP hIConj
  obtain ⟨j,hj⟩:=hFixed.exists
  exact (hEach (η j)).1.2 hj

end GeneralMultibrot.ActualPrimitiveSameCoreFixedLeafInclusion
