/- Source recovery: projected lagged version, fresh kernel check pending.
 Exact compact new-access contact for the SAME selected
completed earlier physical spiral prefix. The chosen canonical
essential gap and actual common physical comparison determine
the new real mark; the old path ends at its literal previous
terminal point. The half reparametrization produces precisely
the completed contact-path fields required by the physical
spiral corridor theorem. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedSelectedTerminalSquare
public import GeneralMultibrot.ActualDLH4CompleteContactApproach
public import GeneralMultibrot.ActualDLH4SpiralCompletePrefix
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_projected_selected_complete_contact {ι κ:Type*}
    {Y Y' U K T V B W L:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' M Q k)(a:Arc P h)(b:Arc Q k)
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {rho pi₀ pi₁:ℂ→ℂ}(Es:EndTransport A.P Ao.P rho A.h Ao.h)(Et:EndTransport D.P Do.P rho D.h Do.h)
    (Eq:EndTransport (Q b.e) Ao.P pi₀ (k b.e) Ao.h)(Ep:EndTransport (P a.e) Do.P pi₁ (h a.e) Do.h)
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)(Jp:∀z∈S D.h,J (z+1)=J z+1)
    (hSq₀:∀z∈S (h a.e),Eq.T (Jg z)=ℒ (Ep.T z))(hSq₁:∀z∈S D.h,Es.T (J z)=ℒ (Et.T z))
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1){χ:ℝ→ℂ}(χc:ContinuousOn χ Ipar)
    (hMid:∀r∈Ipar,Eq.T (Jg ((actualProperPath β).extend r))=χ (s+r*(t-s)))
    {γ:Curve Ipar ℂ}(Z:SpiralCompletedPrefix (T:=T) A RA γ)
    (hw:Z.g 1∈S A.h)(hOld:Es.T (Z.g 1)=χ s)(hP:A.P (Z.g 1)=Z.Γ 1)
    {q:ℂ}(Γ:Path (Z.Γ 1) q)(hΓ:∀v∈Ioo (0:I) 1,Γ v∈U\T)
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)(r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀v∈Ipar,rho (Γ.extend v)=pi₁ (P a.e ((actualProperPath β).extend (r v)))):
    ∃gγ ξ:ℝ→ℂ,∃η:ℝ,Et.k η=Ep.k (β.path 0).re∧
      ContinuousOn gγ (Icc 0 1)∧gγ 0=Z.g 1∧
      (∀v∈Ipar,ξ v∈S D.h∧gγ v=J (ξ v))∧
      ContactWitness A.h D.h J Z.y (gγ 0)∧Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)):=by
  obtain ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hC,hJ⟩:=actual_H4_projected_selected_terminal_square HS HT a b A D RA RD Ao Do Es Et Eq Ep
    Jd Jm Je Jp hSq₀ hSq₁ hU hK hT β hs hst ht χc hMid hw hOld Z.last Γ Z.end' hP hΓ rc rm r0 hPhys
  obtain ⟨gγ,ξ',gc,h0,hEq,hLim⟩:=actual_H4_complete_contact_approach ξc ξm Jd.continuousOn (ξL.mono_right nhdsWithin_le_nhds) hJ
  exact ⟨gγ,ξ',η,hη,gc,h0,hEq,h0.symm ▸ hC,hLim⟩

end GeneralMultibrot.ActualDLRealAttachment
