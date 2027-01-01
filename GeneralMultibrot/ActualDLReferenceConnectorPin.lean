/- Exact old-chart pinning for the selected periodic source
reference's finite connector. Its lower and far paths remain
inside their true physical host collars until the star connector.
The two chosen old lifts of this same connector coincide at
every point, including the common divider. -/
module
public import GeneralMultibrot.ActualDLH4CommonInclusion
public import GeneralMultibrot.ActualDLReferenceExactPrefix

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRoofDeckUniqueness
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- Positive proper prefix stays in one actual host. Once a
single interior point of its true lift is in the selected whole
annular collar image, the entire lifted prefix and its interior
terminal connector are in that same component. -/
theorem actual_H4_lifted_host_prefix_component {ι:Type*}
    {Y W:Set ℂ}{N:ι → Filter ℂ}{P:ι → ℂ → ℂ}{h:ι → ℝ}(H:Sys Y N P h){e:ι}
    {Q L:ℂ → ℂ}{r:ℝ}{M:Filter ℂ}(A:AF W M Q r)
    (hW:IsOpen W)(hWY:W⊆Y)(Lc:ContinuousOn L (S r))
    (Lm:MapsTo L (S r) (S (h e)))(Le:∀z∈S r,P e (L z)=Q z)
    {g:I → ℂ}(gc:ContinuousOn g (Ioc (0:I) 1))
    (gm:MapsTo g (Ioc (0:I) 1) (S (h e)))
    (hPhys:∀t∈Ioc (0:I) 1,P e (g t)∈W)
    {t₀:I}(ht₀:t₀∈Ioc (0:I) 1)(h0:g t₀∈L '' S r):
    ∀t∈Ioc (0:I) 1,g t∈L '' S r:=by
  obtain ⟨w,hw,he⟩:=h0
  have hSub:g '' Ioc (0:I) 1⊆S (h e)∩(P e)⁻¹'W:=by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨gm ht,hPhys t ht⟩
  have hAll: g '' Ioc (0:I) 1⊆connectedComponentIn (S (h e)∩(P e)⁻¹'W) (g t₀):=
    (isPreconnected_Ioc.image _ gc).subset_connectedComponentIn (mem_image_of_mem _ ht₀) hSub
  rw [←he,actual_whole_collar_component H A hW hWY Lc Lm Le w hw] at hAll
  exact fun t ht=>hAll (mem_image_of_mem _ ht)

/-- Old lift of the selected finite source reference connector
is pinned by its actual two whole collar components. Both
continuous physical lifts may use an arbitrary path parameter;
the two genuine endpoint deck constraints eliminate every shift. -/
theorem actual_H4_same_selected_connector_lifts {ι:Type*}
    {Y W₀ W₁:Set ℂ}{N:ι → Filter ℂ}{P:ι → ℂ → ℂ}{h:ι → ℝ}(H:Sys Y N P h)(b:Arc P h)
    {Q₀ Q₁ L₀ L₁:ℂ → ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ Q₀ r₀)(A₁:AF W₁ M₁ Q₁ r₁)
    (hW₁:IsOpen W₁)(hWY₁:W₁⊆Y)
    (L₀m:MapsTo L₀ (S r₀) (S (h b.e)))(L₀e:∀z∈S r₀,P b.e (L₀ z)=Q₀ z)
    (L₀p:∀z∈S r₀,∀n:ℤ,L₀ (z+(n:ℂ))=L₀ z+n)
    (hFib₀:∀z∈S r₀,∀w∈S r₀,Q₀ z=Q₀ w → ∃n:ℤ,w=z+n)
    (L₁d:DifferentiableOn ℂ L₁ (S r₁))(L₁m:MapsTo L₁ (S r₁) (S (h b.f)))
    (L₁e:∀z∈S r₁,P b.f (L₁ z)=Q₁ z)
    (hFib₁:∀z∈S r₁,∀w∈S r₁,Q₁ z=Q₁ w → ∃m:ℤ,w=z+m)
    (L₁low:∃ε>0,∀z∈S r₁,z.im<ε → L₁ z∈S (h b.f/2))
    {g j:I → ℂ}(gc:Continuous g)(jc:Continuous j)
    (gm:∀t:I,g t∈S (h b.e))(jm:∀t:I,j t∈S (h b.e))
    (hPhys:∀t:I,P b.e (g t)=P b.e (j t))
    (hLow:g 0∈L₀ '' S r₀ ∧ j 0∈L₀ '' S r₀)
    (hFar:g 1∈(b.T' ∘ L₁) '' S r₁ ∧ j 1∈(b.T' ∘ L₁) '' S r₁):
    ∀t:I,g t=j t:=by
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck (H.af b.e) A₀ L₀m L₀e L₀p hFib₀ hLow.1 hLow.2 (hPhys 0)
  have hEq:∀t∈(univ:Set I),j t=g t+n:=(H.af b.e).uniq isPreconnected_univ
    jc.continuousOn (gc.add continuous_const).continuousOn (fun t _=>jm t)
    (fun t _=>by rw [(H.af b.e).per (gm t) n];exact (hPhys t).symm) (mem_univ (0:I)) hn
  let Lfar:=b.T' ∘ L₁
  have Lc:ContinuousOn Lfar (S r₁):=b.L.d'.continuousOn.comp L₁d.continuousOn L₁m
  have Lm:MapsTo Lfar (S r₁) (S (h b.e)):=b.L.m'.comp L₁m
  have Le:∀z∈S r₁,P b.e (Lfar z)=Q₁ z:=by
    intro z hz
    change P b.e (b.T' (L₁ z))=Q₁ z
    rw [b.L.symm.c _ (L₁m hz),L₁e _ hz]
  obtain ⟨w,hw,he⟩:=hFar.1
  change Lfar w=g 1 at he
  have hMem:Lfar w+(n:ℂ)∈connectedComponentIn (S (h b.e)∩(P b.e)⁻¹'W₁) (Lfar w):=by
    rw [actual_whole_collar_component H A₁ hW₁ hWY₁ Lc Lm Le w hw,he,←hEq _ (mem_univ (1:I))]
    exact hFar.2
  have hn₀:=actual_whole_collar_translate_zero H b A₁ hW₁ hWY₁ L₁d L₁m L₁e hFib₁ L₁low w hw n hMem
  intro t;simpa [hn₀] using (hEq t (mem_univ _)).symm

end GeneralMultibrot.ActualDLRealAttachment
