/- A single projected physical ring packet built from the chosen
lagged coarse/fine caps, earlier double-sewn cap and exact β-pinned
inclusion. No four independently gauged contact comparisons.
Only auxiliary one-hole inclusion lifts are shifted before either
measured complete contact or native decision is evaluated. -/
module
public import GeneralMultibrot.ActualDLH4ProjectedCommonRing
public import GeneralMultibrot.ActualDLH4NormalizedNestedImage
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false

theorem actual_H4_projected_native_ring_packet
    {YR KR YT KT YA KA V B E:Set ℂ}
    (R:FilledEnd YR KR)(T:FilledEnd YT KT)(A:FilledEnd YA KA)(Inc:NestedInclusion R T)
    (hYR:Disjoint YR KR)(hYT:Disjoint YT KT)(hYA:Disjoint YA KA)
    (hER:E⊆KR)(hBT:B⊆KT)(hEA:E⊆KA)(hBE:B⊆E)
    (hYRV:YR⊆V)(hKRV:KR⊆V)(hYTV:YT⊆V)(hKTV:KT⊆V)
    (hYAV:YA⊆V)(hKAV:KA⊆V)
    (Ao:RingCoordinates V B)(Do:RingCoordinates V E)
    (Aold:RingCoordinates A.D (A.H ''B))(Anew:RingCoordinates A.D (A.H ''E))
    (Told:RingCoordinates T.D (T.H ''B))(Rnew:RingCoordinates R.D (R.H ''E))
    (hB:B.Nonempty)
    {Y Y':Set ℂ}{θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (U₀:UniversalEnd Y (𝓝ˢ (T.H ''B)) θ Q k)
    (U₁:UniversalEnd Y' (𝓝ˢ (R.H ''E)) θ' P h)
    (hY:Y⊆T.D\T.H ''B)(hY':Y'⊆R.D\R.H ''E)
    {Jg:ℂ→ℂ}(Jgd:DifferentiableOn ℂ Jg (S h))(Jgm:MapsTo Jg (S h) (S k))
    (Jge:∀z∈S h,Q (Jg z)=Inc.G (P z)):
    ∃Es:EndTransport Aold.P Ao.P A.Q Aold.h Ao.h,
    ∃Et:EndTransport Anew.P Do.P A.Q Anew.h Do.h,
    ∃Eg:EndTransport Q Ao.P T.Q k Ao.h,
    ∃Ep:EndTransport P Do.P R.Q h Do.h,
    ∃Jn ℒ:ℂ→ℂ,
      DifferentiableOn ℂ Jn (S Anew.h)∧MapsTo Jn (S Anew.h) (S Aold.h)∧
      InjOn Jn (S Anew.h)∧(∀z∈S Anew.h,Aold.P (Jn z)=Anew.P z)∧
      (∀z∈S Anew.h,Jn (z+1)=Jn z+1)∧
      Jn '' S Anew.h=S Aold.h∩(Aold.P ⁻¹'(A.H ''E))ᶜ∧
      (∀z∈S h,Eg.T (Jg z)=ℒ (Ep.T z))∧
      ∀z∈S Anew.h,Es.T (Jn z)=ℒ (Et.T z):=by
  obtain ⟨Es⟩:=actual_H4_filled_to_physical_ring A hYA (hBE.trans hEA) hYAV hKAV Aold Ao
  obtain ⟨Et⟩:=actual_H4_filled_to_physical_ring A hYA hEA hYAV hKAV Anew Do
  obtain ⟨Eg⟩:=actual_H4_canonical_sewn_to_original_ring T hYT hBT hYTV hKTV Told Ao U₀ hY
  obtain ⟨Ep⟩:=actual_H4_canonical_sewn_to_original_ring R hYR hER hYRV hKRV Rnew Do U₁ hY'
  obtain ⟨J,Jd,Jm,Ji,Je,Jp,JIm⟩:=actual_nested_ring_inclusion_lift
    (image_mono hBE) (hB.image A.H) Aold Anew
  obtain ⟨L,Ld,Lm,Li,Le,Lp,LIm⟩:=actual_nested_ring_inclusion_lift hBE hB Ao Do
  obtain ⟨Jn,ℒ,Jnd,Jnm,Jne,Jnp,_,_,_,_,hSq₀,hSq₁⟩:=actual_H4_projected_common_ring_square
    Aold Anew Ao Do Eg Ep Es Et Jgd Jgm Jge
    (fun z hz=>Inc.rel _ (hY' (U₁.af.maps hz)).1)
    Jd Jm Je Jp Ld Lm Le Lp U₁.af.h_pos
  obtain ⟨hInj,hIm⟩:=actual_H4_normalized_nested_image Aold Anew Jnm Jne Jnp
  exact ⟨Es,Et,Eg,Ep,Jn,ℒ,Jnd,Jnm,hInj,Jne,Jnp,hIm,hSq₀,hSq₁⟩

end GeneralMultibrot.ActualDLRealAttachment
