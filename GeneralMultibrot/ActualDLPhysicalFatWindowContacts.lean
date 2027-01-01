/- Actual original fat obstacle contacts at each missed fat petal.
The same chosen hybrid chart transports compact material and the
whole nested behind-window, while the physical one-point
attachment theorem supplies distinct actual outside sectors.
-/
module
public import GeneralMultibrot.ActualDLModelWindowChain
public import GeneralMultibrot.ActualDLFatPrefixMissedContacts
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLModelWindowChain GeneralMultibrot.ActualDLFatPrefixMissedContacts
open GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLPhysicalFatWindowContacts
set_option maxHeartbeats 1800000

/-- A true compact model subset pulls back through the chosen old
phase chart as the full relative compact inverse set. -/
theorem actual_context_model_subset {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    {R:Set ℂ}(hR:R⊆filledJuliaSet d a):C.H.symm '' R=C.K∩C.H⁻¹'R:=by
  ext z;constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,he⟩:=C.Himg.symm ▸ hR hv
    have hEq:C.H.symm v=u:=by rw[←he];simp
    refine ⟨hEq.symm ▸ hu,?_⟩
    change C.H (C.H.symm v)∈R;simpa only[C.H.apply_symm_apply] using hv
  · intro hz;exact ⟨C.H z,hz.2,C.H.symm_apply_apply z⟩

/-- Entire source old-phase slice of a physical tree retains each
model compact leaf or bush in its exact normalized material. -/
theorem actual_context_retained_material {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    {T T':Set ℂ}(hT:C.H ''(T∩C.K)=T'){R:Set ℂ}(hR:R⊆T'):
    C.H.symm ''R⊆T:=by
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩:=hT.symm ▸ hR hv
  have hEq:C.H.symm v=w:=by rw[←he];simp
  exact hEq.symm ▸ hw.1

/-- Full material side transfer at the chosen physical old phase.
All intermediate actual nested model windows remain nested on
that compact phase, even though they need not be globally nested
outside the actual little filled set. -/
theorem actual_context_nested_window_material {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    (V:ℕ→RaySector hd a)(W:(t:ℕ)→MarkedSector C t (V t))
    (hNest:∀t,filledJuliaSet d a∩closure (V (t+1)).reg⊆filledJuliaSet d a∩closure (V t).reg):
    ∀k l,k≤l→C.K∩closure (W l).S.reg⊆C.K∩closure (W k).S.reg:=by
  have h1:∀t,C.K∩closure (W (t+1)).S.reg⊆C.K∩closure (W t).S.reg:=by
    intro t z hz
    have he:C.H z∈filledJuliaSet d a∩closure (V (t+1)).reg:=(MarkedSector.closed_material (W (t+1))) ▸ mem_image_of_mem _ hz
    obtain ⟨v,hv,hEq⟩:=(MarkedSector.closed_material (W t)).symm ▸ hNest _ he
    exact C.H.injective hEq ▸ hv
  intro k l hkl
  induction l, hkl using Nat.le_induction with
  | base=>exact subset_rfl
  | succ l hk ih=>exact (h1 l).trans ih

/-- Actual one-point physical preceding/following attachment
geometry for each omitted fat obstacle; the endpoint y is in the
same selected old physical phase and lies behind one later true
window. This is the precise geometric input to the missed-fat
prefix registry. -/
theorem actual_physical_missed_fat_contact_from_model {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    {T T':Set ℂ}(hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)
    (hTImg:C.H ''(T∩C.K)=T')
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBT:B⊆T')(hBG:B⊆filledJuliaSet d a)
    (R:ℕ→Set ℂ)(V:ℕ→RaySector hd a)(W:(t:ℕ)→MarkedSector C t (V t))
    (hR0:R 0⊆B)(hR:∀t,IsCompact (R t)∧IsPreconnected (R t))
    (hRT:∀t,R t⊆T')(hRG:∀t,R t⊆filledJuliaSet d a)
    (hTouch:∀t,R t∩R (t+1)={(V (t+1)).x})(hDis:∀s t,s+2≤t→Disjoint (R s) (R t))
    (hBP:∀t,0<t→B∩R t⊆{(V t).x})
    (hWin:∀t,R t∩(filledJuliaSet d a∩closure (V (t+1)).reg)={(V (t+1)).x})
    (hNe:∀t,(V t).x≠(V (t+1)).x)
    (hNest:∀t,filledJuliaSet d a∩closure (V (t+1)).reg⊆filledJuliaSet d a∩closure (V t).reg)
    (hAtt:∀t,Attached hd c (C.H.symm ''R t))
    {t k:ℕ}(ht:0<t)(htk:t+1≤k){x y:ℂ}
    (hx:x∈(C.H.symm ''B)\(C.H.symm ''R t))(hy:y∈T\(C.H.symm ''R t))
    (hyK:y∈C.K)(hyW:y∈closure (W k).S.reg):
    ∃P Q:RaySector hd c,P.x=(W t).S.x∧Q.x=(W (t+1)).S.x∧P.x≠Q.x∧
      x∈P.reg∧y∈Q.reg∧P.x∈C.H.symm ''R t∧Q.x∈C.H.symm ''R t∧
      Disjoint (C.H.symm ''R t) P.reg∧Disjoint (C.H.symm ''R t) Q.reg∧
      closure P.reg∩(C.H.symm ''R t)={P.x}∧closure Q.reg∩(C.H.symm ''R t)={Q.x}:=by
  let B₀:=C.H.symm ''B
  let P:ℕ→Set ℂ:=fun t=>C.H.symm ''R t
  let w:ℕ→ℂ:=fun t=>(W (t+1)).S.x
  have hBT₀:B₀⊆T:=actual_context_retained_material C hTImg hBT
  have hPT₀:∀t,P t⊆T:=fun t=>actual_context_retained_material C hTImg (hRT t)
  have hw(t:ℕ):C.H.symm (V (t+1)).x=w t:=by dsimp[w];rw[←(W (t+1)).xImage];simp
  have hTouch₀(t:ℕ):P t∩P (t+1)={w t}:=by
    dsimp[P];rw[←image_inter C.H.symm.injective,hTouch,image_singleton,hw]
  have hDis₀:∀s t,s+2≤t→Disjoint (P s) (P t):=by
    intro s t h
    refine disjoint_left.2 ?_
    rintro z ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact disjoint_left.1 (hDis s t h) hu ((C.H.symm.injective (he.trans hf.symm)).symm ▸ hv)
  have hBP₀:∀t,0<t→B₀∩P t⊆{w (t-1)}:=by
    intro t ht
    dsimp[B₀,P]
    rw[←image_inter C.H.symm.injective]
    rintro z ⟨v,hv,rfl⟩
    have he:v=(V t).x:=mem_singleton_iff.1 (hBP t ht hv)
    rw[he]
    have ht':t-1+1=t:=by omega
    exact mem_singleton_iff.2 (ht' ▸ hw (t-1))
  have hPwin:P t∩closure (W (t+1)).S.reg={w t}:=by
    ext z;constructor
    · rintro ⟨hzP,hzW⟩
      have hz: z∈C.K∩C.H⁻¹'R t:=actual_context_model_subset C (hRG t) ▸ hzP
      have hh:C.H z∈filledJuliaSet d a∩closure (V (t+1)).reg:=MarkedSector.closed_material (W (t+1)) ▸ mem_image_of_mem _ ⟨hz.1,hzW⟩
      have he:C.H z=(V (t+1)).x:=mem_singleton_iff.1 (hWin t ▸ (show C.H z∈R t∩_ from ⟨hz.2,hh⟩))
      exact mem_singleton_iff.2 (C.H.injective (he.trans (W (t+1)).xImage.symm))
    · intro hz
      have he:z=w t:=mem_singleton_iff.1 hz
      subst z
      refine ⟨(hTouch₀ t |>.symm ▸ mem_singleton _).1,?_⟩
      have hh:(W (t+1)).S.x∈closure (W (t+1)).S.reg∩filledJuliaSet d c:=((W (t+1)).S.closed_filled C.hc).symm ▸ Or.inr (mem_singleton _)
      exact hh.1
  have hne₀:w (t-1)≠w t:=by
    have he:t-1+1=t:=by omega
    dsimp[w];rw[he]
    intro he'
    exact hNe t ((W t).xImage.symm.trans ((congrArg C.H he').trans (W (t+1)).xImage))
  have hyW':y∈closure (W (t+1)).S.reg:=(actual_context_nested_window_material C V W hNest (t+1) k htk ⟨hyK,hyW⟩).2
  obtain ⟨U,V',hU,hV',hNe',hUx,hVy,hUP,hVP,hUD,hVD,hUC,hVC⟩:=
    actual_missed_fat_pair_contacts C.hc hT hTc hTG (hB.image C.H.symm.continuous)
      (hBc.image _ C.H.symm.continuous.continuousOn) hBT₀ P w (image_mono hR0)
      (fun t=>⟨(hR t).1.image C.H.symm.continuous,(hR t).2.image _ C.H.symm.continuous.continuousOn⟩)
      hPT₀ hTouch₀ hDis₀ hBP₀ t ht (W (t+1)).S rfl hPwin hne₀ (hAtt t) hx hy hyW'
  have he:t-1+1=t:=by omega
  change U.x=(W (t-1+1)).S.x at hU
  rw[he] at hU
  exact ⟨U,V',hU,hV',hNe',hUx,hVy,hUP,hVP,hUD,hVD,hUC,hVC⟩

end GeneralMultibrot.ActualDLPhysicalFatWindowContacts
