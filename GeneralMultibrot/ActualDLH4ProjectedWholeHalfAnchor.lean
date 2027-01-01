/- Source recovery: projected lagged version, fresh kernel check pending.
 Exact new zero-marker ordinary anchor of the selected
periodic proper reference, and its same old real line
contact. Both are obtained in the actual physical common
rings; the included new local access tends to precisely the
old lift point obtained from the actual common-divider
reference, not a distinct integer translate. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedWholeHalfOldLine
public import GeneralMultibrot.ActualDLH4ProjectedSelectedNewAccess
public import GeneralMultibrot.ActualDLH4CommonRingTerminalContact
public import GeneralMultibrot.ActualDLH4NormalizedNestedImage
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_projected_whole_half_anchor_contact {ι κ:Type*}
    {Y Y' U K T V B W L:Set ℂ}{N:ι → Filter ℂ}{M:κ → Filter ℂ}
    {P:ι → ℂ → ℂ}{Q:κ → ℂ → ℂ}{h:ι → ℝ}{k:κ → ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' M Q k)(a:Arc P h)(b:Arc Q k)
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {rho pi₀ pi₁:ℂ → ℂ}(Es:EndTransport A.P Ao.P rho A.h Ao.h)(Et:EndTransport D.P Do.P rho D.h Do.h)
    (Eq:EndTransport (Q b.e) Ao.P pi₀ (k b.e) Ao.h)
    (Ep:EndTransport (P a.e) Do.P pi₁ (h a.e) Do.h)
    {J Jg ℒ:ℂ → ℂ}
    (Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)(Jp:∀z∈S D.h,J (z+1)=J z+1)
    (hSq₀:∀z∈S (h a.e),Eq.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S D.h,Es.T (J z)=ℒ (Et.T z))
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {x:ℝ}{w p q:ℂ}(hw:w∈S A.h)(hP:A.P w=p)(hMark:MixedContactLabel (T:=T) A RA x w)
    (hLine:Tendsto (fun t:ℝ=>Eq.T (Jg (π.path (H4half (Set.projIcc 0 1 zero_le_one t)))))
      (𝓝[>] (0:ℝ)) (𝓝 (Es.T w)))
    (Γ:Path p q)(hp:p∈T)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\T)
    (hPhys:∀t:I,0<t → rho (Γ t)=pi₁ (P a.e (π.path (H4half t)))):
    ∃η:ℝ,∃ξ:ℝ → ℂ,Et.k η=Ep.k (π.path 0).re∧
      ContinuousOn ξ Ipar ∧ MapsTo ξ Ipar (S D.h)∧
      (∀t∈Ipar,D.P (ξ t)=Γ.extend t)∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S D.h] (η:ℂ))∧
      Tendsto (D.theta∘Γ.extend) (𝓝[>] 0) (𝓝 (RD.axisPhase η))∧
      ContactWitness A.h D.h J x w ∧ Tendsto (J∘ξ) (𝓝[>] 0) (𝓝 w):=by
  let r:ℝ → ℝ:=fun t=>t/2
  have rc:Continuous r:=continuous_id.div_const _
  have rm:MapsTo r Ipar Ipar:=fun t ht=>⟨by dsimp [r];linarith [ht.1],by dsimp [r];linarith [ht.2]⟩
  have r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply (actual_positive_scale_lower_nhds (show (0:ℝ)<1/2 by norm_num)).congr
    intro t;dsimp [r];ring
  have hPhys':∀t∈Ipar,rho (Γ.extend t)=pi₁ (P a.e ((actualProperPath π).extend (r t))):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨(rm ht).1.le,(rm ht).2.le⟩]
    exact hPhys _ ht.1
  obtain ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hNew⟩:=actual_H4_projected_selected_new_access HS a D RD Do Et Ep hU hT
    π Γ hp hΓ rc.continuousOn rm r0 hPhys'
  have hπm:MapsTo (actualProperPath π).extend Ipar (S (h a.e)):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact π.interior _ ht
  have hEq:∀t∈Ipar,Es.T (J (ξ t))=Eq.T (Jg ((actualProperPath π).extend (r t))):=by
    intro t ht;rw [hSq₁ _ (ξm ht),hNew _ ht,←hSq₀ _ (hπm (rm ht))]
  have hF:(fun t:ℝ=>Eq.T (Jg (π.path (H4half (Set.projIcc 0 1 zero_le_one t)))))
      =ᶠ[𝓝[>] (0:ℝ)] (Es.T∘J∘ξ):=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
    have hr:H4half ⟨t,ht.1.le,ht.2.le⟩=(⟨r t,(rm ht).1.le,(rm ht).2.le⟩:I):=Subtype.ext rfl
    rw [hr]
    have he:=(hEq _ ht).symm
    rw [Path.extend_apply (actualProperPath π) ⟨(rm ht).1.le,(rm ht).2.le⟩] at he
    exact he
  have hLimit:Tendsto (Es.T∘J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (Es.T w)):=hLine.congr' hF
  have hPhase:=(actual_reflected_general_phase RD η).comp ξL
  have hOrd:Tendsto (D.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η)):=by
    apply hPhase.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change D.theta (D.P (ξ t))=D.theta (Γ.extend t)
    rw [ξP _ ht]
  have Ji:=(actual_H4_normalized_nested_image A D Jm Je Jp).2
  obtain ⟨hC,hJ⟩:=actual_H4_common_ring_terminal_contact hU hK hT A D RA Ao Es Jd Jm Je Ji Γ ξc ξm ξP hw hP hMark hLimit
  exact ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hOrd,hC,hJ⟩

end GeneralMultibrot.ActualDLRealAttachment
