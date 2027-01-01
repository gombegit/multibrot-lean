/- Strong low collar into the selected genuine embedded target
host rather than an arbitrary full projection preimage. Since
the actual inflated compact Ephys lies in both filled caps, the
fixed NestedInclusion's already chosen common physical chart
O contains it. The WHOLE canonical low strip eventually lies in
that physical neighborhood, where inclusion is literally Ht∘Hs⁻¹.
No global sewn inversion is used. -/
module
public import GeneralMultibrot.ActualDLH4ReferenceInclusion
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualNestedFilledEndInclusion
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_embedded_fine_low_collar_with_local {Y Y' K K' X Z E B Ω W Wloc:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    {P:ℂ→ℂ}{h:ℝ}(A:AF X (𝓝ˢ (R.H '' E)) P h)
    (hEK:E⊆K)(hEK':E⊆K')(hEΩ:E⊆Ω)(hΩ:IsOpen Ω)
    (hWloc:IsOpen Wloc)(hEloc:E⊆Wloc)
    (hInc:MapsTo I.G X Z)(hZ:Z⊆T.D∩T.Q⁻¹'Bᶜ)
    (hW:T.H '' ((Ω∩I.O∩R.V∩T.V∩Wloc)\B)⊆W):
    ∃r∈Ioo 0 h,∀z∈S r,I.G (P z)∈W:=by
  let U:=Ω∩I.O∩R.V∩T.V∩Wloc
  have hU:IsOpen U:=(((hΩ.inter I.openO).inter R.Vjordan.isOpen).inter T.Vjordan.isOpen).inter hWloc
  have hEU:E⊆U:=fun z hz=>⟨⟨⟨⟨hEΩ hz,I.KO (hEK' hz)⟩,R.KV (hEK hz)⟩,T.KV (hEK' hz)⟩,hEloc hz⟩
  have hU':IsOpen (R.H ''U):=R.H.isOpenMap _ hU
  have hNear:R.H ''U∈𝓝ˢ (R.H '' E):=hU'.mem_nhdsSet.mpr (image_mono hEU)
  obtain ⟨r,hr,hm⟩:=actual_H4_fine_low_physical (W:=R.H ''U) A hNear (fun _ hz=>hz.1)
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨u,hu,he⟩:=hm z hz
  have hz':z∈S h:=⟨hz.1,hz.2.trans hr.2⟩
  have hQ: T.Q (I.G (P z))=u:=by
    rw [←he,I.phys _ hu.1.1.1.2]
    exact T.QH hu.1.2
  have hOff:u∉B:=by
    intro huB
    exact (hZ (hInc (A.maps hz'))).2 (hQ.symm ▸ huB)
  apply hW
  refine ⟨u,⟨hu,hOff⟩,?_⟩
  rw [←he,I.phys _ hu.1.1.1.2]

end GeneralMultibrot.ActualDLRealAttachment
