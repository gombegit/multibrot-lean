/-
Exact physical attachment transport through a genuine compact
filled-set chart. No boundary orientation or identity of unfolded
ray phases is assumed: connected-component boundary bumping identifies
the unique physical contact in each chart, and two distinct model
contacts force distinct source contacts.
-/
module
public import GeneralMultibrot.ActualDLFatThinEndpointGeometry
public import GeneralMultibrot.ActualDLAttachmentSectorMarks
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLFatThinEndpointGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLClipAttachment GeneralMultibrot.ActualDLObstacleContacts
open GeneralMultibrot.ActualDLAttachmentSectorMarks
namespace GeneralMultibrot.ActualDLContactChartTransport
set_option maxHeartbeats 1100000

/-- A true compact chart transports a single marked attachment
contact to the exact marked contact of the corresponding
physical component in the model. -/
theorem actual_contact_transports_chart {d e:ℕ}{hd:2≤d}{he:2≤e}{c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet e)
    {P K P' K':Set ℂ}(hP:IsCompact P)(hPc:IsPreconnected P)(hPG:P⊆filledJuliaSet d c)
    (hK:IsCompact K)(hKN:K.Nonempty)(hKP:K⊆P)
    (hP'G:P'⊆filledJuliaSet e a)
    {J:ℂ→ℂ}(hJ:ContinuousOn J P)(hJi:InjOn J P)(hJp:J ''P⊆P')(hJk:J ''K=K')
    (R:RaySector hd c)(S:RaySector he a)
    (hR:R.x∈K)(hS:S.x∈K')
    (hRD:Disjoint K R.reg)(hSD:Disjoint K' S.reg)
    (hRCl:closure R.reg∩K={R.x})(hSCl:closure S.reg∩K'={S.x})
    {z:ℂ}(hz:z∈P\K)(hzR:z∈R.reg)(hzS:J z∈S.reg):
    J R.x=S.x:=by
  let C:=connectedComponentIn (P\K) z
  have hC:C⊆P\K:=connectedComponentIn_subset _ _
  have hCpre:IsPreconnected C:=isPreconnected_connectedComponentIn
  have hzC:z∈C:=mem_connectedComponentIn hz
  have hCR:C⊆R.reg:=actual_connected_material_in_sector hc R hCpre
    (fun w hw=>hPG (hC hw).1) (fun h=>(hC h).2 hR) hzC hzR
  obtain ⟨x,hxC,hxK⟩:=actual_compact_component_bumps hP hPc hK hKN hKP hz
  have hx:R.x=x:= (mem_singleton_iff.1 (hRCl ▸ (show x∈closure R.reg∩K from ⟨closure_mono hCR hxC,hxK⟩))).symm
  have hCP:C⊆P:=hC.trans diff_subset
  have hJC:IsPreconnected (J ''C):=hCpre.image _ (hJ.mono hCP)
  have hJCP:J ''C⊆P':=(image_mono hCP).trans hJp
  have hJCK:Disjoint (J ''C) K':=by
    refine disjoint_left.2 ?_
    rintro _ ⟨w,hw,rfl⟩ h
    obtain ⟨u,hu,heq⟩:=hJk.symm ▸ h
    have heu:=hJi (hKP hu) (hCP hw) heq
    exact (hC hw).2 (heu ▸ hu)
  have hJCS:J ''C⊆S.reg:=actual_connected_material_in_sector ha S hJC (hJCP.trans hP'G)
    (fun h=>disjoint_left.1 hJCK h hS) (mem_image_of_mem _ hzC) hzS
  haveI:NeBot (𝓝[C] x):=mem_closure_iff_nhdsWithin_neBot.1 hxC
  have hJL:Tendsto J (𝓝[C] x) (𝓝 (J x)):=(hJ.continuousWithinAt (hKP hxK)).mono hCP
  have hJxCl:J x∈closure (J ''C):=mem_closure_of_tendsto hJL ((show ∀ᶠ w:ℂ in 𝓝[C] x,w∈C from self_mem_nhdsWithin).mono fun _ hz=>mem_image_of_mem _ hz)
  have heq:J x=S.x:=mem_singleton_iff.1 (hSCl ▸ (show J x∈closure S.reg∩K' from
    ⟨closure_mono hJCS hJxCl,hJk ▸ mem_image_of_mem _ hxK⟩))
  rwa[hx]

/-- Actual source marked contacts are distinct whenever the
corresponding true model component attachments are distinct.
This does not identify arbitrary accesses at one cusp. -/
theorem actual_distinct_contacts_pullback {d e:ℕ}{hd:2≤d}{he:2≤e}{c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet e)
    {P K P' K':Set ℂ}(hP:IsCompact P)(hPc:IsPreconnected P)(hPG:P⊆filledJuliaSet d c)
    (hK:IsCompact K)(hKN:K.Nonempty)(hKP:K⊆P)
    (hP'G:P'⊆filledJuliaSet e a)
    {J:ℂ→ℂ}(hJ:ContinuousOn J P)(hJi:InjOn J P)(hJp:J ''P⊆P')(hJk:J ''K=K')
    (R₁ R₂:RaySector hd c)(S₁ S₂:RaySector he a)
    (hR₁:R₁.x∈K)(hR₂:R₂.x∈K)(hS₁:S₁.x∈K')(hS₂:S₂.x∈K')
    (hRD₁:Disjoint K R₁.reg)(hRD₂:Disjoint K R₂.reg)
    (hSD₁:Disjoint K' S₁.reg)(hSD₂:Disjoint K' S₂.reg)
    (hRCl₁:closure R₁.reg∩K={R₁.x})(hRCl₂:closure R₂.reg∩K={R₂.x})
    (hSCl₁:closure S₁.reg∩K'={S₁.x})(hSCl₂:closure S₂.reg∩K'={S₂.x})
    {z w:ℂ}(hz:z∈P\K)(hw:w∈P\K)
    (hzR:z∈R₁.reg)(hwR:w∈R₂.reg)(hzS:J z∈S₁.reg)(hwS:J w∈S₂.reg)
    (hne:S₁.x≠S₂.x):R₁.x≠R₂.x:=by
  have h1:=actual_contact_transports_chart hc ha hP hPc hPG hK hKN hKP hP'G hJ hJi hJp hJk
    R₁ S₁ hR₁ hS₁ hRD₁ hSD₁ hRCl₁ hSCl₁ hz hzR hzS
  have h2:=actual_contact_transports_chart hc ha hP hPc hPG hK hKN hKP hP'G hJ hJi hJp hJk
    R₂ S₂ hR₂ hS₂ hRD₂ hSD₂ hRCl₂ hSCl₂ hw hwR hwS
  intro h
  exact hne (h1.symm.trans ((congrArg J h).trans h2))

end GeneralMultibrot.ActualDLContactChartTransport
