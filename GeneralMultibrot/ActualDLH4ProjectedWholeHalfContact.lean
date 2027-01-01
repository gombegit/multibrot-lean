/- Completed reference contact from the actual two beta halves
of the SAME selected proper source/target reference. One joined
old attachment determines the old line, and the same source
half determines the genuine new ordinary mark and contact curve.
All four ring transports are projected into the original plane. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedWholeHalfAnchor
public import GeneralMultibrot.ActualDLH4CompleteContactApproach
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_projected_whole_half_contact {ι κ:Type*}
    {X Y U K T V B W L:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {rho pi₀ pi₁:ℂ→ℂ}(Es:EndTransport A.P Ao.P rho A.h Ao.h)(Et:EndTransport D.P Do.P rho D.h Do.h)
    (Eq:EndTransport (Q b.e) Ao.P pi₀ (k b.e) Ao.h)(Ep:EndTransport (P a.e) Do.P pi₁ (h a.e) Do.h)
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)(Jp:∀z∈S D.h,J (z+1)=J z+1)
    (Jgd:DifferentiableOn ℂ Jg (S (h a.e)))(Jgm:MapsTo Jg (S (h a.e)) (S (k b.e)))
    (Jge:∀z∈S (h a.e),pi₀ (Q b.e (Jg z))=pi₁ (P a.e z))
    (hSq₀:∀z∈S (h a.e),Eq.T (Jg z)=ℒ (Ep.T z))(hSq₁:∀z∈S D.h,Es.T (J z)=ℒ (Et.T z))
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)
    (B₀:PhysicalAttachment T K (U\K)){p β:ℂ}(hp:p∈B₀.B∩(T\K))
    (Γ:Path B₀.p β)(Λ:Path p β)
    (hΓ:∀t:I,0<t→Γ t∈B₀.B)(hΛ:∀t:I,Λ t∈B₀.B)
    (hΛT:∀t∈Ioo (0:I) 1,Λ t∈U\T)
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hNear₀:∀t:I,0<t→pi₁ (P a.e (π.path (H4half t)))=rho (Λ t))
    (hNear₁:∀t:I,0<t→pi₀ (Q b.e (ζ.path (H4half t)))=rho (Γ t))
    (hPin:Jg (π.path (H4half 1))=ζ.path (H4half 1)):
    ∃x η:ℝ,∃w:ℂ,∃g₀ ξ₀:ℝ→ℂ,
      Es.k x=Eq.k (ζ.path 0).re∧Et.k η=Ep.k (π.path 0).re∧
      A.P w=p∧w∈S A.h∧MixedContactLabel (T:=T) A RA x w∧
      ContinuousOn g₀ (Icc 0 1)∧g₀ 0=w∧
      (∀t∈Ioo (0:ℝ) 1,ξ₀ t∈S D.h∧g₀ t=J (ξ₀ t))∧
      ContactWitness A.h D.h J x (g₀ 0)∧Tendsto ξ₀ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ))∧
      Tendsto (D.theta∘Λ.extend) (𝓝[>] 0) (𝓝 (RD.axisPhase η)):=by
  obtain ⟨x,w,hx,hMark,hPw,hw,hLine⟩:=actual_H4_projected_whole_half_old_line (X:=X) (N:=N)
    HT a b Jgd Jgm Jge hU hK A RA Ao Es Eq B₀ hp Γ Λ hΓ hΛ ζ π hNear₀ hNear₁ hPin
  obtain ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hOrd,hC,hJ⟩:=actual_H4_projected_whole_half_anchor_contact
    HS HT a b A D RA RD Ao Do Es Et Eq Ep Jd Jm Je Jp hSq₀ hSq₁ hU hK hT π hw hPw hMark hLine
    Λ hp.2.1 hΛT (fun t ht=>(hNear₀ t ht).symm)
  obtain ⟨g₀,ξ₀,gc,h0,hEq,hLim⟩:=actual_H4_complete_contact_approach
    ξc ξm Jd.continuousOn (ξL.mono_right nhdsWithin_le_nhds) hJ
  exact ⟨x,η,w,g₀,ξ₀,hx,hη,hPw,hw,hMark,gc,h0,hEq,h0.symm ▸ hC,hLim,hOrd⟩

end GeneralMultibrot.ActualDLRealAttachment
