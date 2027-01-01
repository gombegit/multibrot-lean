/- Source recovery: projected lagged version, fresh kernel check pending.
 Entire exact selected terminal contact via common ring square.
The new actual physical access starts at the earlier physical
prefix endpoint, its real canonical mark is pinned in the
common fine ring, and the normalized nested inclusion has the
same image as the actual old canonical essential middle. The
terminal old strip point and compact contact witness are
therefore literally the already selected smooth prefix's end. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedSelectedNewAccess
public import GeneralMultibrot.ActualDLH4CommonRingTerminalContact
public import GeneralMultibrot.ActualDLH4NormalizedNestedImage
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_projected_selected_terminal_square {ι κ:Type*}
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
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t ≤ 1)
    {χ:ℝ → ℂ}(χc:ContinuousOn χ Ipar)
    (hMid:∀r∈Ipar,Eq.T (Jg ((actualProperPath β).extend r))=χ (s+r*(t-s)))
    {w:ℂ}(hw:w∈S A.h)(hOld:Es.T w=χ s)
    {x:ℝ}(hMark:MixedContactLabel (T:=T) A RA x w)
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)(hP:A.P w=p)
    (hΓ:∀v∈Ioo (0:I) 1,Γ v∈U\T)
    {r:ℝ → ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀v∈Ipar,rho (Γ.extend v)=pi₁ (P a.e ((actualProperPath β).extend (r v)))):
    ∃η:ℝ,∃ξ:ℝ → ℂ,Et.k η=Ep.k (β.path 0).re∧
      ContinuousOn ξ Ipar ∧ MapsTo ξ Ipar (S D.h)∧
      (∀v∈Ipar,D.P (ξ v)=Γ.extend v)∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S D.h] (η:ℂ))∧
      ContactWitness A.h D.h J x w∧
      Tendsto (J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 w):=by
  obtain ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hNew⟩:=actual_H4_projected_selected_new_access HS a D RD Do Et Ep
    hU hT β Γ hp hΓ rc rm r0 hPhys
  have hβm:MapsTo (actualProperPath β).extend Ipar (S (h a.e)):=by
    intro u hu;rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩];exact β.interior _ hu
  have he:∀u∈Ipar,Es.T (J (ξ u))=χ (s+r u*(t-s)):=by
    intro u hu
    rw [hSq₁ _ (ξm hu),hNew _ hu,←hSq₀ _ (hβm (rm hu)),hMid _ (rm hu)]
  have hParam:Tendsto (fun u:ℝ=>s+r u*(t-s)) (𝓝[>] (0:ℝ)) (𝓝 s):=by
    simpa using ((r0.mono_right nhdsWithin_le_nhds).mul_const (t-s)).const_add s
  have hχL:Tendsto (fun u:ℝ=>χ (s+r u*(t-s))) (𝓝[>] (0:ℝ)) (𝓝 (Es.T w)):=by
    rw [hOld]
    exact (χc.continuousAt (isOpen_Ioo.mem_nhds hs)).tendsto.comp hParam
  have hLimit:Tendsto (Es.T∘J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (Es.T w)):=hχL.congr'
    ((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun u hu=>(he _ hu).symm)
  have Ji:=(actual_H4_normalized_nested_image A D Jm Je Jp).2
  obtain ⟨hC,hJ⟩:=actual_H4_common_ring_terminal_contact hU hK hT A D RA Ao Es Jd Jm Je Ji Γ ξc ξm ξP hw hP hMark hLimit
  exact ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hC,hJ⟩

end GeneralMultibrot.ActualDLRealAttachment
