/- One target native star section for the selected actual class,
independent of which of the two depth-specific proper references
was used to construct the metric atlas. The near integer is fixed by
the same whole attached annulus; the distinct far roof excludes it
unless zero. This retains a single common β target pin. -/
module
public import GeneralMultibrot.ActualDLReferenceProperStarCorners
public import GeneralMultibrot.ActualDLH4AllSelectedMiddlePin
public import GeneralMultibrot.ActualDLH4LocalInclusionAlignment
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_one_target_star_section
    {ι:Type*}{Y Δ W₀ W₁:Set ℂ}{N:ι→Filter ℂ}{Q:ι→ℂ→ℂ}{h:ι→ℝ}
    (HT:Sys Y N Q h)(b:Arc Q h)(hΔ:IsPreconnected Δ)
    {Q₀ Q₁ L₀ L₁ U V:ℂ→ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ Q₀ r₀)(A₁:AF W₁ M₁ Q₁ r₁)
    (hW₁:IsOpen W₁)(hWY₁:W₁⊆Y)
    (L₀m:MapsTo L₀ (S r₀) (S (h b.e)))(L₀e:∀z∈S r₀,Q b.e (L₀ z)=Q₀ z)
    (L₀p:∀z∈S r₀,∀n:ℤ,L₀ (z+(n:ℂ))=L₀ z+n)
    (hFib₀:∀z∈S r₀,∀w∈S r₀,Q₀ z=Q₀ w→∃n:ℤ,w=z+n)
    (L₁d:DifferentiableOn ℂ L₁ (S r₁))(L₁m:MapsTo L₁ (S r₁) (S (h b.f)))
    (L₁e:∀z∈S r₁,Q b.f (L₁ z)=Q₁ z)
    (hFib₁:∀z∈S r₁,∀w∈S r₁,Q₁ z=Q₁ w→∃n:ℤ,w=z+n)
    (L₁low:∃ε>0,∀z∈S r₁,z.im<ε→L₁ z∈S (h b.f/2))
    (Uc:ContinuousOn U Δ)(Vc:ContinuousOn V Δ)
    (Um:MapsTo U Δ (S (h b.e)))(Vm:MapsTo V Δ (S (h b.e)))
    (Ue:∀z∈Δ,Q b.e (U z)=z)(Ve:∀z∈Δ,Q b.e (V z)=z)
    {p q:ℂ}(hp:p∈Δ)(hq:q∈Δ)
    (hU₀:U p∈L₀ '' S r₀)(hV₀:V p∈L₀ '' S r₀)
    (hU₁:U q∈(b.T'∘ L₁) '' S r₁)(hV₁:V q∈(b.T'∘ L₁) '' S r₁):
    EqOn U V Δ:=by
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck (HT.af b.e) A₀ L₀m L₀e L₀p hFib₀
    hU₀ hV₀ ((Ue _ hp).trans (Ve _ hp).symm)
  have hEq:∀z∈Δ,V z=U z+n:=(HT.af b.e).uniq (g:=fun z=>U z+(n:ℂ)) hΔ Vc (Uc.add continuousOn_const) Vm
    (fun z hz=>by rw [(HT.af b.e).per (Um hz) n,Ue _ hz,Ve _ hz]) hp hn
  let Lfar:=b.T'∘ L₁
  have Lfarc:ContinuousOn Lfar (S r₁):=b.L.d'.continuousOn.comp L₁d.continuousOn L₁m
  have Lfarm:MapsTo Lfar (S r₁) (S (h b.e)):=b.L.m'.comp L₁m
  have Lfare:∀z∈S r₁,Q b.e (Lfar z)=Q₁ z:=by
    intro z hz;change Q b.e (b.T' (L₁ z))=Q₁ z
    rw [b.L.symm.c _ (L₁m hz),L₁e _ hz]
  obtain ⟨w,hw,he⟩:=hU₁
  change Lfar w=U q at he
  have hMem:Lfar w+(n:ℂ)∈connectedComponentIn (S (h b.e)∩(Q b.e)⁻¹'W₁) (Lfar w):=by
    rw [GeneralMultibrot.ActualDLRoofDeckUniqueness.actual_whole_collar_component HT A₁ hW₁ hWY₁ Lfarc Lfarm Lfare w hw,he,←hEq _ hq]
    exact hV₁
  have hn₀:=GeneralMultibrot.ActualDLRoofDeckUniqueness.actual_whole_collar_translate_zero HT b A₁ hW₁ hWY₁ L₁d L₁m L₁e hFib₁ L₁low w hw n hMem
  exact fun z hz=>by simpa [hn₀] using (hEq z hz).symm

/-- Instantiate the exact common target section from the two
actual proper H1 references in the same original b.J, using the
true physical star/host corner theorem for each reference. -/
theorem actual_H4_proper_refs_one_star_section
    {ι:Type*}{Y Δ W₀ W₁ O₀ O₁:Set ℂ}{N:ι→Filter ℂ}{Q:ι→ℂ→ℂ}{h:ι→ℝ}
    (HT:Sys Y N Q h)(b:Arc Q h)(hΔ:IsPreconnected Δ)
    {Q₀ Q₁ U V:ℂ→ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ Q₀ r₀)(A₁:AF W₁ M₁ Q₁ r₁)
    (E₀:EndTransport Q₀ (Q b.e) id r₀ (h b.e))
    (E₁:EndTransport Q₁ (Q b.f) id r₁ (h b.f))
    (hW₀:IsOpen W₀)(hWY₀:W₀⊆Y)(hW₁:IsOpen W₁)(hWY₁:W₁⊆Y)
    (hC₀:IsPreconnected (Δ∩W₀))(hC₁:IsPreconnected (Δ∩W₁))
    (hO₀:O₀∈N b.e)(hOW₀:O₀∩Y⊆W₀)(hO₁:O₁∈N b.f)(hOW₁:O₁∩Y⊆W₁)
    (hFib₀:∀z∈S r₀,∀w∈S r₀,Q₀ z=Q₀ w→∃n:ℤ,w=z+n)
    (hFib₁:∀z∈S r₁,∀w∈S r₁,Q₁ z=Q₁ w→∃n:ℤ,w=z+n)
    (hLow₁:∃ε>0,∀z∈S r₁,z.im<ε→E₁.T z∈S (h b.f/2))
    (ζ η:ProperIdealPath (h b.e) 0 (h b.e) univ b.J)(ξ ψ:C(I,ℂ))
    (hξ:∀t∈Ioo (0:I) 1,ξ t∈Δ)(hψ:∀t∈Ioo (0:I) 1,ψ t∈Δ)
    (Uc:ContinuousOn U Δ)(Um:MapsTo U Δ (S (h b.e)))(Ue:∀z∈Δ,Q b.e (U z)=z)
    (Vc:ContinuousOn V Δ)(Vm:MapsTo V Δ (S (h b.e)))(Ve:∀z∈Δ,Q b.e (V z)=z)
    (hU:∀t∈Ioo (0:I) 1,U (ξ t)=ζ.path t)
    (hV:∀t∈Ioo (0:I) 1,V (ψ t)=η.path t)
    {p q:ℂ}(hp:p∈Δ∩W₀)(hq:q∈Δ∩W₁):
    EqOn U V Δ:=by
  obtain ⟨u,hu,v,hv,_,_,huU,hvU⟩:=actual_H4_proper_star_corners HT b hW₀ hW₁ hWY₀ hWY₁
    hC₀ hC₁ A₀ A₁ E₀ E₁ hO₀ hOW₀ hO₁ hOW₁ ζ ξ hξ Uc Um Ue hU hp hq
  obtain ⟨u',hu',v',hv',_,_,huV,hvV⟩:=actual_H4_proper_star_corners HT b hW₀ hW₁ hWY₀ hWY₁
    hC₀ hC₁ A₀ A₁ E₀ E₁ hO₀ hOW₀ hO₁ hOW₁ η ψ hψ Vc Vm Ve hV hp hq
  have hFarU:U q∈(b.T'∘E₁.T) '' S r₁:=by
    refine ⟨v,hv,?_⟩
    change b.T' (E₁.T v)=U q
    rw [hvU,b.L.l _ (Um hq.1)]
  have hFarV:V q∈(b.T'∘E₁.T) '' S r₁:=by
    refine ⟨v',hv',?_⟩
    change b.T' (E₁.T v')=V q
    rw [hvV,b.L.l _ (Vm hq.1)]
  exact actual_H4_one_target_star_section HT b hΔ A₀ A₁ hW₁ hWY₁
    E₀.m (fun z hz=>E₀.c z hz) (actual_H4_complex_deck_one E₀.per) hFib₀
    E₁.d E₁.m (fun z hz=>E₁.c z hz) hFib₁ hLow₁ Uc Vc Um Vm Ue Ve hp.1 hq.1
    ⟨u,hu,huU⟩ ⟨u',hu',huV⟩ hFarU hFarV

end GeneralMultibrot.ActualDLRealAttachment
