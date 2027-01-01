/- Genuine common physical one-hole comparison maps for H4.
The whole sewn end may meet other fine holes; its projection
does nevertheless carry the exact one chosen inner hole and
its entire complement to the corresponding ORIGINAL one-hole
ring, because the filled cap is the only preimage of its old
physical compact set and is locally embedded. -/
module
public import GeneralMultibrot.ActualDLH4CommonPhysicalRingSquare
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.ActualFilledInnerWidthMonotonicity
public import GeneralMultibrot.ActualDLEmbeddedEndTransport

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualLocalInnerEndTransport GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- Actual global filled projection has precisely the chosen
physical subcompact as preimage inside the entire sewn domain.
No injectivity away from the actual glued cap is asserted. -/
theorem actual_H4_filled_subcompact_preimage {Y K B:Set ℂ}(A:FilledEnd Y K)
    (hYK:Disjoint Y K)(hBK:B⊆K):
    A.D∩A.Q ⁻¹'B=A.H ''B:=by
  apply subset_antisymm
  · rintro z ⟨hz,hzB⟩
    have hzC:z∈A.C:=by
      by_contra hn
      exact disjoint_left.1 hYK (A.exterior ⟨hz,hn⟩) (hBK hzB)
    obtain ⟨w,hw,he⟩:=A.HC.symm ▸ hzC
    have h: A.Q z=w:=by rw [←he];exact A.QH (A.KV hw)
    exact ⟨w,h ▸ hzB,he⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨A.HV (mem_image_of_mem A.H (A.KV (hBK hw))),by
      have he:A.Q (A.H w)=w:=A.QH (A.KV (hBK hw))
      change A.Q (A.H w)∈B;rw [he];exact hw⟩

/-- The actual arbitrary sewn projection onto the common
physical ring admits a degree-one true end transport, even
though the whole projection may have more than one sheet. -/
theorem actual_H4_filled_to_physical_ring {Y K B V:Set ℂ}(A:FilledEnd Y K)
    (hYK:Disjoint Y K)(hBK:B⊆K)(hYV:Y⊆V)(hKV:K⊆V)
    (As:RingCoordinates A.D (A.H ''B))(Ao:RingCoordinates V B):
    Nonempty (EndTransport As.P Ao.P A.Q As.h Ao.h):=by
  have hExact:=actual_H4_filled_subcompact_preimage A hYK hBK
  have hRange:MapsTo A.Q A.D V:=by
    intro z hz
    by_cases he:z∈A.C
    · exact hKV (A.Qcap.mapsTo he)
    · exact hYV (A.exterior ⟨hz,he⟩)
  have hMap:MapsTo A.Q (A.D\A.H ''B) (V\B):=by
    intro z hz
    exact ⟨hRange hz.1,fun hb=>hz.2 (hExact ▸ ⟨hz.1,hb⟩)⟩
  have hBH:A.H ''B⊆A.H ''A.V:=image_mono (hBK.trans A.KV)
  have hJD:InjOn A.Q (A.H ''A.V):=by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    have h1:A.Q (A.H z)=z:=A.QH hz
    have h2:A.Q (A.H w)=w:=A.QH hw
    rw [h1,h2] at he
    exact congrArg A.H he
  have hBmaps:MapsTo A.Q (A.H ''B) B:=by
    rintro _ ⟨z,hz,rfl⟩
    have he:A.Q (A.H z)=z:=A.QH (A.KV (hBK hz))
    rw [he]
    exact hz
  have hEnd:=actual_local_physical_cover_end_approach A.Dopen (show A.D\A.H ''B⊆A.D from sdiff_subset)
    (hBH.trans A.HV) A.Qdiff.continuousOn hBmaps As.chart.af
  have hNear:A.H ''A.V ∈ 𝓝ˢ (A.H ''B):=(A.H.isOpenMap _ A.Vjordan.isOpen).mem_nhdsSet.mpr hBH
  obtain ⟨τ,hτ,hLow⟩:=As.chart.af.low (A.H ''A.V) hNear
  have hτ':0<min τ As.h:=lt_min hτ As.chart.af.h_pos
  have hJlow:InjOn A.Q (As.P '' S (min τ As.h)):=hJD.mono (by
    rintro z ⟨w,hw,rfl⟩;exact hLow w ⟨hw.1,hw.2.trans_le (min_le_right _ _)⟩ (hw.2.trans_le (min_le_left _ _)))
  exact actual_inner_end_transport_from_local_injectivity As.chart Ao.chart
    (A.Qdiff.mono sdiff_subset) hMap hEnd ⟨_,hτ',hJlow⟩

/-- The actual multi-hole canonical end goes to the same
common physical one-hole annulus by the literal inclusion.
This construction needs no global cyclic fiber property on
the original universal cover. -/
theorem actual_H4_canonical_to_physical_ring {Y V K:Set ℂ}{θ P:ℂ → ℂ}{h:ℝ}
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(B:RingCoordinates V K)(hY:Y⊆V\K):
    Nonempty (EndTransport P B.P id h B.h):=
  actual_inner_end_transport_from_local_injectivity A B.chart differentiableOn_id
    (fun z hz=>hY hz) (fun O hO=>A.af.low O hO) ⟨h,A.af.h_pos,injOn_id _⟩

/-- Both original canonical ends and both actual sewn one-hole
rings now have exact degree-one maps into the common original
nested physical rings. The genuine locally injective sewn map,
not a fictitious global chart identification, supplies them. -/
theorem actual_H4_four_physical_transports {Y₀ K₀ V B T Y Y':Set ℂ}
    (A:FilledEnd Y₀ K₀)(hYK:Disjoint Y₀ K₀)(hTV:T⊆K₀)(hBT:B⊆T)
    (hYV:Y₀⊆V)(hKV:K₀⊆V)
    (As:RingCoordinates A.D (A.H ''B))(Ds:RingCoordinates A.D (A.H ''T))
    (Ao:RingCoordinates V B)(Do:RingCoordinates V T)
    {P Q θ θ':ℂ → ℂ}{h k:ℝ}
    (G₀:UniversalEnd Y (𝓝ˢ B) θ Q k)(G₁:UniversalEnd Y' (𝓝ˢ T) θ' P h)
    (hG₀:Y⊆V\B)(hG₁:Y'⊆V\T):
    Nonempty (EndTransport Q Ao.P id k Ao.h) ∧ Nonempty (EndTransport P Do.P id h Do.h) ∧
      Nonempty (EndTransport As.P Ao.P A.Q As.h Ao.h) ∧ Nonempty (EndTransport Ds.P Do.P A.Q Ds.h Do.h):=
  ⟨actual_H4_canonical_to_physical_ring G₀ Ao hG₀,actual_H4_canonical_to_physical_ring G₁ Do hG₁,
    actual_H4_filled_to_physical_ring A hYK (hBT.trans hTV) hYV hKV As Ao,
    actual_H4_filled_to_physical_ring A hYK hTV hYV hKV Ds Do⟩

end GeneralMultibrot.ActualDLRealAttachment
