/- Exact actual reference contact of the fixed Fat half pair in
the SAME earlier sewn cap and common ring square. The auxiliary
physical marker paths are the literal selected source/target
near halves; no freely chosen occupied mark or phase remains. -/
module
public import GeneralMultibrot.ActualDLH4FixedFatReferenceAttachment
public import GeneralMultibrot.ActualDLH4ProjectedWholeHalfContact
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualALMeasuredSelection (OriginalFatStagePacket)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false

theorem actual_H4_fixed_fat_projected_reference_contact
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k₀:Fin p)(hq:2≤q)(hs:0<s)
    {Y K E:Set ℂ}(A:FilledEnd Y K)
    {z:ℂ}(hE:E=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k₀) z)
    (hBase:actualFlower N.L k₀⊆E)(hEK:E⊆K)
    (hBc:IsCompact (actualFlower N.L k₀))(hBp:IsPreconnected (actualFlower N.L k₀))
    (hBn:(actualFlower N.L k₀).Nonempty)(hEc:IsCompact E)(hEp:IsPreconnected E)
    (Γ:Path ((F.C k₀).H.symm ((F.fat k₀).V (s+1)).x) ((F.C k₀).H.symm F.β))
    (Λ:Path ((F.C k₀).H.symm ((F.fat k₀).V 1).x) ((F.C k₀).H.symm F.β))
    (hΓ:∀t:I,0<t→Γ t∈(F.C k₀).H.symm '' ((F.fat k₀).V 1).reg∩A.V)
    (hΛ:∀t:I,0<t→Λ t∈(F.C k₀).H.symm '' ((F.fat k₀).V 1).reg∩A.V)
    (hΓE:∀t∈Ioo (0:I) 1,Γ t∉E)
    {ι κ:Type*}{YS YT V₀ V₁ B₀ E₀:Set ℂ}{N₀:ι→Filter ℂ}{N₁:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N₀ P h)(HT:Sys YT N₁ Q k)(a:Arc P h)(b:Arc Q k)
    (Aold:RingCoordinates A.D (A.H ''actualFlower N.L k₀))(Anew:RingCoordinates A.D (A.H ''E))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (RD:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (Ao:RingCoordinates V₀ B₀)(Do:RingCoordinates V₁ E₀)
    {π₀ π₁:ℂ→ℂ}(Es:EndTransport Aold.P Ao.P A.Q Aold.h Ao.h)
    (Et:EndTransport Anew.P Do.P A.Q Anew.h Do.h)
    (Eg:EndTransport (Q b.e) Ao.P π₀ (k b.e) Ao.h)
    (Ep:EndTransport (P a.e) Do.P π₁ (h a.e) Do.h)
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S Anew.h))(Jm:MapsTo J (S Anew.h) (S Aold.h))
    (Je:∀z∈S Anew.h,Aold.P (J z)=Anew.P z)(Jp:∀z∈S Anew.h,J (z+1)=J z+1)
    (Jgd:DifferentiableOn ℂ Jg (S (h a.e)))(Jgm:MapsTo Jg (S (h a.e)) (S (k b.e)))
    (Jge:∀z∈S (h a.e),π₀ (Q b.e (Jg z))=π₁ (P a.e z))
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S Anew.h,Es.T (J z)=ℒ (Et.T z))
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hNear₀:∀t:I,0<t→π₁ (P a.e (π.path (H4half t)))=Γ t)
    (hNear₁:∀t:I,0<t→π₀ (Q b.e (ζ.path (H4half t)))=Λ t)
    (hPin:Jg (π.path (H4half 1))=ζ.path (H4half 1)):
    ∃x η:ℝ,∃w:ℂ,∃g₀ ξ₀:ℝ→ℂ,
      Es.k x=Eg.k (ζ.path 0).re∧Et.k η=Ep.k (π.path 0).re∧
      Aold.P w=A.H ((F.C k₀).H.symm ((F.fat k₀).V (s+1)).x)∧
      w∈S Aold.h∧MixedContactLabel (T:=A.H ''E) Aold RA x w∧
      ContinuousOn g₀ (Icc 0 1)∧g₀ 0=w∧
      (∀t∈Ioo (0:ℝ) 1,ξ₀ t∈S Anew.h∧g₀ t=J (ξ₀ t))∧
      ContactWitness Aold.h Anew.h J x (g₀ 0)∧Tendsto ξ₀ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
      Tendsto (Anew.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η)):=by
  obtain ⟨W,hW,hNew,hΓW,hΛW,hQΓ,hQΛ⟩:=actual_H4_fixed_fat_reference_attachment F k₀ hq hs A
    hE hBase hEK hBc hBp hBn hEc hEp Γ Λ hΓ hΛ
  let C:=F.C k₀
  let Fat:=F.fat k₀
  let w:=A.H (C.H.symm (Fat.V (s+1)).x)
  let β:=A.H (C.H.symm F.β)
  let Ω:Path W.p β:=
    {toFun:=A.H∘Λ,continuous_toFun:=A.H.continuous.comp Λ.continuous,
     source':=by change A.H (Λ 0)=W.p;rw [Λ.source,←hW],
     target':=by change A.H (Λ 1)=β;rw [Λ.target] <;> rfl}
  let Ξ:Path w β:=
    {toFun:=A.H∘Γ,continuous_toFun:=A.H.continuous.comp Γ.continuous,
     source':=by change A.H (Γ 0)=w;rw [Γ.source] <;> rfl,
     target':=by change A.H (Γ 1)=β;rw [Γ.target] <;> rfl}
  have hΞ:∀t∈Ioo (0:I) 1,Ξ t∈A.D\A.H ''E:=by
    intro t ht
    refine ⟨A.HV (mem_image_of_mem _ (hΓ t ht.1).2),?_⟩
    rintro ⟨u,hu,he⟩
    exact hΓE t ht (A.H.injective he ▸ hu)
  obtain ⟨x,η,v,g₀,ξ₀,hx,hη,hP,hv,hMark,gc,h0,hPair,hCW,hL,hOrd⟩:=
    actual_H4_projected_whole_half_contact HS HT a b Aold Anew RA RD Ao Do Es Et Eg Ep
      Jd Jm Je Jp Jgd Jgm Jge hSq₀ hSq₁ A.Dopen
      (hBc.image A.H.continuous) (hEc.image A.H.continuous) W hNew Ω Ξ hΛW hΓW hΞ ζ π
      (fun t ht=>(hNear₀ t ht).trans (hQΓ t).symm)
      (fun t ht=>(hNear₁ t ht).trans (hQΛ t ht).symm) hPin
  have hOrd':Tendsto (Anew.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η)):=by
    apply hOrd.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change Anew.theta (Ξ.extend t)=Anew.theta (A.H (Γ.extend t))
    rw [Path.extend_apply Ξ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply Γ ⟨ht.1.le,ht.2.le⟩]
    rfl
  exact ⟨x,η,v,g₀,ξ₀,hx,hη,hP,hv,hMark,gc,h0,hPair,hCW,hL,hOrd'⟩

end GeneralMultibrot.ActualDLRealAttachment
