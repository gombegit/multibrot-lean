/- Genuine one-way local fixed-class inclusion for two DIFFERENT
reference hybrid charts and physical input caps, on one common
physical Tan source. A sufficiently narrow second output cap lies in
the first and the common actual base-conjugacy room. Re-center the
TRUE same-label hybrids by their fixed centralizer, then apply
actual marked exterior idempotence on the output cap. -/
module
public import GeneralMultibrot.ActualPrimitiveCrossBaseHybridTransport
public import GeneralMultibrot.ActualPrimitiveIdempotenceOnlyOutputConjugacy
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveCrossBaseHybridTransport
open GeneralMultibrot.ActualPrimitiveIdempotenceOnlyOutputConjugacy
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveCrossChartFixedInclusion
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_cross_chart_fixed_class_inclusion
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hHy₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hHy₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    {Z V₁ V₂ W:Set ℂ}{q₀:Tan d Z}(hV₁:V₁⊆Z)(hV₂:V₂⊆Z)
    (hWo:IsOpen W)(hWb:Bornology.IsBounded W)
    (hK₁:H₁ ''filledJuliaSet d y⊆W)(hK₂:H₂ ''filledJuliaSet d y⊆W)
    (hConj₁:∀z,H₁ z∈W→fn q₀ (H₁ z)=H₁ (criticalIter d y z))
    (hConj₂:∀z,H₂ z∈W→fn q₀ (H₂ z)=H₂ (criticalIter d y z))
    {l₁ a₁ h₁ b₁ c₁ e₁ l₂ a₂ h₂ b₂ c₂ e₂:ℝ}{χ₁ χ₂:ℂ→ℝ}
    (he₂:0<e₂)(hl₂:0<l₂)(hla₂:l₂<a₂)(hac₂:a₂<c₂/(d:ℝ))
    (hbc₂:b₂<c₂)(hce₂:c₂/(d:ℝ)<e₂)(heb₂:e₂<b₂)
    (hLow₂:∀z,matedGreen d y H₂ z≤l₂→χ₂ z=0)
    (hPlateau₂:∀z,matedGreen d y H₂ z∈Icc a₂ b₂→χ₂ z=1)
    (hHigh₂:∀z,c₂≤matedGreen d y H₂ z→χ₂ z=0)
    (hW₂W:closure (cap d y H₂ e₂)⊆W)
    (hW₂₁:cap d y H₂ e₂⊆cap d y H₁ e₁)
    (hB₂:EqOn (fn (tanRestrict hV₂ q₀)) (conjugateIter d y H₂) V₂)
    (A₁:Projection d y H₁ V₁ (tanRestrict hV₁ q₀) l₁ a₁ h₁ b₁ c₁ e₁ χ₁)
    (A₂:Projection d y H₂ V₂ (tanRestrict hV₂ q₀) l₂ a₂ h₂ b₂ c₂ e₂ χ₂):
    ∀ᶠ q in 𝓝 q₀,A₁.proj (tanRestrict hV₁ q)=tanRestrict A₁.sub (tanRestrict hV₁ q)→
      A₂.proj (tanRestrict hV₂ q)=tanRestrict A₂.sub (tanRestrict hV₂ q):=by
  let ρ₁:=tanRestrict (d:=d) hV₁
  let ρ₂:=tanRestrict (d:=d) hV₂
  let p₁:=ρ₁ q₀
  let p₂:=ρ₂ q₀
  let W₁:=cap d y H₁ e₁
  let W₂:=cap d y H₂ e₂
  have hρT₁:Tendsto ρ₁ (𝓝 q₀) (𝓝 p₁):=ρ₁.continuous.continuousAt.tendsto
  have hρT₂:Tendsto ρ₂ (𝓝 q₀) (𝓝 p₂):=ρ₂.continuous.continuousAt.tendsto
  by_contra hN
  have hBad:∃ᶠ q in 𝓝 q₀,
      (A₁.proj (ρ₁ q)=tanRestrict A₁.sub (ρ₁ q)∧
       A₂.proj (ρ₂ q)≠tanRestrict A₂.sub (ρ₂ q))∧
      ρ₁ q∈ball p₁ A₁.ε∧ρ₂ q∈ball p₂ A₂.ε:=by
    have h:=not_eventually.1 hN
    have h':∃ᶠ q in 𝓝 q₀,A₁.proj (ρ₁ q)=tanRestrict A₁.sub (ρ₁ q)∧
       A₂.proj (ρ₂ q)≠tanRestrict A₂.sub (ρ₂ q):=h.mono fun q hq=>by
      refine ⟨?_,?_⟩
      · by_contra hn;exact hq (fun he=>False.elim (hn he))
      · intro he;exact hq (fun _=>he)
    exact h'.and_eventually ((hρT₁.eventually_mem (ball_mem_nhds _ A₁.εpos)).and
      (hρT₂.eventually_mem (ball_mem_nhds _ A₂.εpos)))
  obtain ⟨q,hqT,hq⟩:=exists_seq_forall_of_frequently hBad
  let s₁ j:=ρ₁ (q j)
  let s₂ j:=ρ₂ (q j)
  have hs₁:∀j,s₁ j∈ball p₁ A₁.ε:=fun j=>(hq j).2.1
  have hs₂:∀j,s₂ j∈ball p₂ A₂.ε:=fun j=>(hq j).2.2
  have hs₁T:Tendsto s₁ atTop (𝓝 p₁):=hρT₁.comp hqT
  have hs₂T:Tendsto s₂ atTop (𝓝 p₂):=hρT₂.comp hqT
  obtain ⟨hM₁,hΦ₁,hΦ₁I,hJ₁,hJ₁I⟩:=A₁.seq s₁ hs₁ hs₁T
  obtain ⟨hM₂,hΦ₂,hΦ₂I,hJ₂,hJ₂I⟩:=A₂.seq s₂ hs₂ hs₂T
  have hRet₁:∀j z,A₁.J (s₁ j) z∈W₁→fn (q j) (A₁.J (s₁ j) z)=
      A₁.J (s₁ j) (criticalIter d y z):=by
    intro j z hz
    have hz₁:A₁.J (s₁ j) z∈V₁:=A₁.sub hz
    rw[←fn_tanRestrict_eq hV₁ _ (subset_closure hz₁),
      ←fn_tanRestrict_eq A₁.sub _ (subset_closure hz),←(hq j).1.1,
      A₁.ret _ (hs₁ j) _ (subset_closure hz),(A₁.J (s₁ j)).symm_apply_apply]
  have hW₂compact:IsCompact (closure W₂):=(actual_mated_open_cap hd hy H₂ he₂).2.2.2.1
  obtain ⟨J',β',hJ'Q,hJ'0,hJ'Hy,hJ'T,hJ'IT,hRet'⟩:=
    actual_recenter_hybrid_sequence hd hH₁ hH₂ hH₁0 hH₂0 hHy₁ hHy₂ hWo hWb hK₁ hK₂
      hConj₁ hConj₂ hW₂compact hW₂W hW₂₁
      (fun j=>A₁.Jqc _ (hs₁ j)) (fun j=>A₁.Jzero _ (hs₁ j))
      (fun j=>A₁.hybrid _ (hs₁ j)) hJ₁ hJ₁I hRet₁
  obtain ⟨N,hN⟩:=eventually_atTop.1 hRet'
  let σ:ℕ→ℕ:=fun j=>j+N
  have hσ:Tendsto σ atTop atTop:=tendsto_add_atTop_nat N
  have hσN(j:ℕ):N≤σ j:=by dsimp[σ];omega
  have reindex {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}(hF:∀z,Joint F G z):
      ∀z,Joint (fun j=>F (σ j)) G z:=fun z=>(hF z).at (hσ.comp tendsto_fst) tendsto_snd
  let t:ℝ:=(c₂/(d:ℝ)+e₂)/2
  have hct:c₂/(d:ℝ)<t:=by dsimp[t];linarith
  have hte:t<e₂:=by dsimp[t];linarith
  have htb:t<b₂:=hte.trans heb₂
  have hNew:=actual_fixed_label_idempotence_from_output_conjugacy hd hy hH₂ hH₂0
    hl₂ hla₂ hac₂ hbc₂ hct hte htb A₂.sub (q:=fun j=>s₂ (σ j)) (q₀:=p₂) hB₂
    (fun j=>A₂.Φqc _ (hs₂ (σ j)))
    (fun j=>A₂.Jqc _ (hs₂ (σ j))) (fun j=>hJ'Q (σ j))
    (fun j=>A₂.Jzero _ (hs₂ (σ j))) (fun j=>hJ'0 (σ j))
    (fun j=>A₂.hybrid _ (hs₂ (σ j))) (fun j=>hJ'Hy (σ j))
    (reindex hJ₂) (reindex hJ'IT) (reindex hJ'T) (reindex hΦ₂)
    (fun j z hz=>(A₂.matching _ (hs₂ (σ j)) z hz).2.1)
    (fun j=>A₂.Φeq _ (hs₂ (σ j))) hLow₂ hPlateau₂ hHigh₂
    (fun j=>A₂.Leq _ (hs₂ (σ j))) (fun j=>A₂.Lhol _ (hs₂ (σ j)))
    (g:=fun j=>A₂.proj (s₂ (σ j)))
    (fun j z hz=>by
      have he:=A₂.ret _ (hs₂ (σ j)) (A₂.J (s₂ (σ j)) z) (subset_closure hz)
      rw [(A₂.J (s₂ (σ j))).symm_apply_apply] at he
      exact he)
    (fun j z hz=>by
      rw[fn_tanRestrict_eq hV₂ _ (subset_closure (A₂.sub hz))]
      exact hN (σ j) (hσN j) z hz)
  obtain ⟨j,hj⟩:=hNew.exists
  exact (hq (σ j)).1.2 hj

end GeneralMultibrot.ActualPrimitiveCrossChartFixedInclusion
