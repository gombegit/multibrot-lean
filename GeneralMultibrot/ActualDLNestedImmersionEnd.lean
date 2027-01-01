/-
Actual marked degree-one end transport of the true nested filled
inclusion ι. It is only locally injective around the smaller marked
physical wave obstacle; no global injectivity of the immersed chart.
-/
module
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualLocalInnerEndTransport

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- A compact true old obstacle contained in the common cap is
carried by the actual nested inclusion with exact earlier preimage,
regularity, and genuine degree-one marked peripheral end transport.
The source/target ring coordinates may be independently chosen. -/
theorem actual_nested_immersion_wave_transport {Y Y' K K' T:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(M:NestedInclusion A B)
    (hTK:T⊆K') 
    (I:RingCoordinates A.D (A.H '' T))(J:RingCoordinates B.D (B.H '' T)):
    Nonempty (EndTransport I.P J.P M.G I.h J.h):=by
  have hTsub:T⊆M.O:=hTK.trans M.KO
  have hAT:A.H '' T⊆A.D:=(image_mono hTsub).trans M.AO
  have hBT:B.H '' T⊆B.D:=(image_mono hTsub).trans M.BO
  have hGT:MapsTo M.G (A.H '' T) (B.H '' T):=by
    rintro _ ⟨z,hz,rfl⟩
    rw [M.phys z (hTsub hz)]
    exact mem_image_of_mem _ hz
  have hEnd:∀O∈𝓝ˢ (B.H '' T),∃δ>0,∀z∈S I.h,z.im<δ→M.G (I.P z)∈O:=by
    intro O hO
    obtain ⟨V,hVo,hV,hVO⟩:=mem_nhdsSet_iff_exists.mp hO
    let W:=A.D∩M.G⁻¹'V
    have hWo:IsOpen W:=M.diff.continuousOn.isOpen_inter_preimage A.Dopen hVo
    have hTW:A.H '' T⊆W:=fun z hz=>⟨hAT hz,hV (hGT hz)⟩
    obtain ⟨δ,hδ,hδW⟩:=I.chart.af.low W (hWo.mem_nhdsSet.mpr hTW)
    exact ⟨δ,hδ,fun z hz hl=>hVO (hδW z hz hl).2⟩
  have hLocal:∃τ>0,InjOn M.G (I.P '' S τ):=by
    have hO:IsOpen (A.H '' M.O):=A.H.isOpenMap _ M.openO
    obtain ⟨δ,hδ,hδO⟩:=I.chart.af.low _ (hO.mem_nhdsSet.mpr (image_mono hTsub))
    let τ:=min δ I.h/2
    have hτ:0<τ:=half_pos (lt_min hδ I.chart.af.h_pos)
    have hτh:τ<I.h:=(half_lt_self (lt_min hδ I.chart.af.h_pos)).trans_le (min_le_right _ _)
    have hτδ:τ<δ:=(half_lt_self (lt_min hδ I.chart.af.h_pos)).trans_le (min_le_left _ _)
    refine ⟨τ,hτ,?_⟩
    have hS:I.P '' S τ⊆A.H '' M.O:=by
      rintro _ ⟨z,hz,rfl⟩
      exact hδO z ⟨hz.1,hz.2.trans hτh⟩ (hz.2.trans hτδ)
    intro z hz w hw he
    obtain ⟨x,hx,rfl⟩:=hS hz
    obtain ⟨y,hy,rfl⟩:=hS hw
    rw [M.phys _ hx,M.phys _ hy] at he
    rw [B.H.injective he]
  exact actual_inner_end_transport_from_local_injectivity I.chart J.chart
    (M.diff.mono sdiff_subset) (M.earlierMaps T hTK) hEnd hLocal

end GeneralMultibrot.ActualDLRealAttachment
