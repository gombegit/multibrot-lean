/- Exactly the zero split of the same literal common-ring
square. The old strip lower ideal point is recovered by
the genuine injective end transport inverse germ, not by
asserting global inverse of an arbitrary canonical map. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedSelectedNewAccess
public import GeneralMultibrot.ActualDLH4CompleteContactApproach
public import GeneralMultibrot.ActualALEndTransportInverseGerm
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualALEndTransportInverseGerm
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_raw_zero_projected_contact {ι κ:Type*}
    {Y Y' U K T V B W L:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(a:Arc P h)(b:Arc Q k)
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {rho pi₀ pi₁:ℂ→ℂ}(Es:EndTransport A.P Ao.P rho A.h Ao.h)
    (Et:EndTransport D.P Do.P rho D.h Do.h)
    (Eg:EndTransport (Q b.e) Ao.P pi₀ (k b.e) Ao.h)
    (Ep:EndTransport (P a.e) Do.P pi₁ (h a.e) Do.h)
    (hEs:InjOn Es.T (S A.h))
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S D.h,Es.T (J z)=ℒ (Et.T z))
    (hU:IsOpen U)(hT:IsCompact T)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {t:ℝ}(ht:0<t){χ:ℝ→ℂ}{x:ℝ}
    (hχ:Tendsto χ (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)))
    (hMid:∀r∈Ipar,Eg.T (Jg ((actualProperPath β).extend r))=χ (r*t))
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)(hΓ:∀v∈Ioo (0:I) 1,Γ v∈U\T)
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀v∈Ipar,rho (Γ.extend v)=pi₁ (P a.e ((actualProperPath β).extend (r v)))):
    ∃η:ℝ,∃g ξ:ℝ→ℂ,Et.k η=Ep.k (β.path 0).re∧
      ContinuousOn g (Icc 0 1)∧g 0=(x:ℂ)∧
      (∀v∈Ipar,ξ v∈S D.h∧g v=J (ξ v))∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)):=by
  obtain ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hNew⟩:=actual_H4_projected_selected_new_access HS a D RD Do Et Ep
    hU hT β Γ hp hΓ rc rm r0 hPhys
  have hβm:MapsTo (actualProperPath β).extend Ipar (S (h a.e)):=by
    intro u hu
    rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
    exact β.interior _ hu
  have he:∀u∈Ipar,Es.T (J (ξ u))=χ (r u*t):=by
    intro u hu
    rw [hSq₁ _ (ξm hu),hNew _ hu,←hSq₀ _ (hβm (rm hu)),hMid _ (rm hu)]
  have hScale:Tendsto (fun u:ℝ=>r u*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    convert (actual_positive_scale_lower_nhds ht).comp r0 using 1
    ext u;change r u*t=t*r u;ring
  have hLim:Tendsto (Es.T∘J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)):=
    (hχ.comp hScale).congr' ((show ∀ᶠ u:ℝ in 𝓝[>] (0:ℝ),u∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun u hu=>(he _ hu).symm)
  have hLimS:Tendsto (Es.T∘J∘ξ) (𝓝[>] (0:ℝ)) (𝓝[S Ao.h] (Es.k x:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨hLim,(show ∀ᶠ u:ℝ in 𝓝[>] (0:ℝ),u∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun u hu=>Es.m (Jm (ξm hu))⟩
  have hInv:= (actual_end_transport_inverse_germ A.chart.af.h_pos Es hEs x).2.comp hLimS
  have hJ:Tendsto (J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    apply hInv.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    exact hEs.leftInvOn_invFunOn (Jm (ξm hu))
  obtain ⟨g,ξ',gc,h0,hEq,hL⟩:=actual_H4_complete_contact_approach ξc ξm Jd.continuousOn
    (ξL.mono_right nhdsWithin_le_nhds) hJ
  exact ⟨η,g,ξ',hη,gc,h0,hEq,hL⟩

theorem actual_H4_raw_zero_projected_contact_from_old_trace {ι κ:Type*}
    {Y Y' U K T V B W L:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(a:Arc P h)(b:Arc Q k)
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {rho pi₀ pi₁:ℂ→ℂ}(Es:EndTransport A.P Ao.P rho A.h Ao.h)
    (Et:EndTransport D.P Do.P rho D.h Do.h)
    (Eg:EndTransport (Q b.e) Ao.P pi₀ (k b.e) Ao.h)
    (Ep:EndTransport (P a.e) Do.P pi₁ (h a.e) Do.h)
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S D.h,Es.T (J z)=ℒ (Et.T z))
    (hU:IsOpen U)(hT:IsCompact T)(hK:IsCompact K)(hKT:K⊆T)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {t:ℝ}(ht:0<t){χ:ℝ→ℂ}{x:ℝ}
    (hχ:Tendsto χ (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)))
    (hMid:∀r∈Ipar,Eg.T (Jg ((actualProperPath β).extend r))=χ (r*t))
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hΓ:∀v∈Ioo (0:I) 1,Γ v∈U\T)
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀v∈Ipar,rho (Γ.extend v)=pi₁ (P a.e ((actualProperPath β).extend (r v))))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)
    (χc:ContinuousOn χ Ipar)(χm:MapsTo χ Ipar (S Ao.h))
    (hOldPhys:∀u∈Ipar,rho (Γ.extend u)=Ao.P (χ (r u*t)))
    (ht1:t≤1):
    ∃η:ℝ,∃g ξ:ℝ→ℂ,Et.k η=Ep.k (β.path 0).re∧
      ContinuousOn g (Icc 0 1)∧g 0=(x:ℂ)∧
      (∀v∈Ipar,ξ v∈S D.h∧g v=J (ξ v))∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)):=by
  obtain ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hNew⟩:=actual_H4_projected_selected_new_access HS a D RD Do Et Ep
    hU hT β Γ (hKT hp) hΓ rc rm r0 hPhys
  have hβm:MapsTo (actualProperPath β).extend Ipar (S (h a.e)):=by
    intro u hu
    rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
    exact β.interior _ hu
  have he:∀u∈Ipar,Es.T (J (ξ u))=χ (r u*t):=by
    intro u hu
    rw [hSq₁ _ (ξm hu),hNew _ hu,←hSq₀ _ (hβm (rm hu)),hMid _ (rm hu)]
  have hScale:Tendsto (fun u:ℝ=>r u*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    convert (actual_positive_scale_lower_nhds ht).comp r0 using 1
    ext u;change r u*t=t*r u;ring
  have hLim:Tendsto (Es.T∘J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)):=
    (hχ.comp hScale).congr' ((show ∀ᶠ u:ℝ in 𝓝[>] (0:ℝ),u∈Ipar from Ioo_mem_nhdsGT one_pos).mono fun u hu=>(he _ hu).symm)
  have hΓold:∀u∈Ioo (0:I) 1,Γ u∈U\K:=fun u hu=>⟨(hΓ u hu).1,fun hk=>(hΓ u hu).2 (hKT hk)⟩
  let w:ℝ→ℂ:=fun u=>χ (r u*t)
  have hu:MapsTo (fun u:ℝ=>r u*t) Ipar Ipar:=fun u hu=>⟨mul_pos (rm hu).1 ht,
    (mul_le_of_le_one_right (rm hu).1.le ht1).trans_lt (rm hu).2⟩
  have wm:MapsTo w Ipar (S Ao.h):=χm.comp hu
  have wc:ContinuousOn w Ipar:=χc.comp (rc.mul continuousOn_const) hu
  have wL:Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)):=hχ.comp hScale
  obtain ⟨x',hx',hOrd⟩:=actual_H4_mark_of_open_access hU hK A RA Ao.chart.af Es Γ hp hΓold wm wL hOldPhys
  have hX:x'=x:=Es.km.injective hx'
  subst x'
  have hΓm:MapsTo Γ.extend Ipar (U\K):=by
    intro u hu
    rw [Path.extend_apply _ ⟨hu.1.le,hu.2.le⟩]
    exact hΓold _ hu
  obtain ⟨gOld,gcOld,gmOld,gPOld,gLOld⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair
    (hU.sdiff hK.isClosed) (fun _ hz=>hz.2) A.chart.af RA x Γ.continuous_extend.continuousOn hΓm hOrd
  have hOldL:Tendsto (Es.T∘gOld) (𝓝[>] (0:ℝ)) (𝓝 (Es.k x:ℂ)):=(Es.low _).comp gLOld
  have hSame:=actual_H4_equal_lifts_same_lower Ao.chart.af
    (Es.d.continuousOn.comp gcOld gmOld) wc (Es.m.comp gmOld) wm
    (fun u hu=>by
      change Ao.P (Es.T (gOld u))=Ao.P (w u)
      rw [Es.c _ (gmOld hu),gPOld _ hu,hOldPhys _ hu]) hOldL wL
  have hPoint:∀u∈Ipar,J (ξ u)=gOld u:=by
    intro u hu
    obtain ⟨n,hn⟩:=A.fibers (gOld u) (gmOld hu) (J (ξ u)) (Jm (ξm hu)) (by
      rw [gPOld _ hu,Je _ (ξm hu),ξP _ hu])
    have hPer:Es.T (J (ξ u))=Es.T (gOld u)+(n:ℂ):=by
      rw [hn,actual_nested_lift_period_int Es.per _ (gmOld hu)]
    have hEq:Es.T (J (ξ u))=Es.T (gOld u):=(he _ hu).trans (hSame _ hu).symm
    have hInt:(n:ℂ)=0:=add_left_cancel ((hPer.symm.trans hEq).trans (add_zero (Es.T (gOld u))).symm)
    rw [hn,hInt,add_zero]
  have hJ:Tendsto (J∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    apply (gLOld.mono_right nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    exact (hPoint _ hu).symm
  obtain ⟨g,ξ',gc,h0,hEq,hL⟩:=actual_H4_complete_contact_approach ξc ξm Jd.continuousOn
    (ξL.mono_right nhdsWithin_le_nhds) hJ
  exact ⟨η,g,ξ',hη,gc,h0,hEq,hL⟩

end GeneralMultibrot.ActualDLRealAttachment
