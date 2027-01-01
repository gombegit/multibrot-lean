/-
True small common physical source collar for two different sewn
source caps (the selected lagged source and the earlier original
source). Each actual cap homeomorphism embeds the SAME original
small physical ring. The calibrated real ordinary marks agree
exactly through the common physical fine ring after a single
integer shift. Source recovery only; fresh kernel check pending.
-/
module
public import GeneralMultibrot.ActualDLH4ProjectedSmallCollarAlignment
public import GeneralMultibrot.ActualDLEmbeddedEndTransport
public import GeneralMultibrot.ActualLocalInnerEndTransport
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLEmbeddedEndTransport GeneralMultibrot.ActualLocalInnerEndTransport
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_H4_lagged_small_physical_aligned_collar
    {Y K Y' K' W E YS V:Set ℂ}
    (R:FilledEnd Y K)(A:FilledEnd Y' K')
    (hW:IsOpen W)(hEW:E⊆W)(hWR:W⊆R.V)(hWA:W⊆A.V)
    (X:RingCoordinates W E)(D:RingCoordinates A.D (A.H ''E))(Do:RingCoordinates V E)
    {P θ:ℂ→ℂ}{h:ℝ}(G:UniversalEnd YS (𝓝ˢ (R.H ''E)) θ P h)
    (hGY:MapsTo R.H (W\E) YS)
    (Et:EndTransport D.P Do.P A.Q D.h Do.h)(Ep:EndTransport P Do.P R.Q h Do.h):
    ∃Esg:EndTransport X.P P R.H X.h h,∃Esl:EndTransport X.P D.P A.H X.h D.h,
      ∀x:ℝ,Ep.k (Esg.k x)=Et.k (Esl.k x):=by
  have hEnd:∀O∈𝓝ˢ (R.H ''E),∃δ>0,∀z∈S X.h,z.im<δ→R.H (X.P z)∈O:=by
    intro O hO
    have hPre:R.H⁻¹'O∈𝓝ˢ E:=by
      apply mem_nhdsSet_iff_forall.mpr
      intro x hx
      exact R.H.continuous.continuousAt.preimage_mem_nhds
        (mem_nhdsSet_iff_forall.mp hO _ (mem_image_of_mem _ hx))
    exact X.chart.af.low _ hPre
  obtain ⟨Esg⟩:=actual_inner_end_transport_from_local_injectivity X.chart G
    (R.Hdiff.mono (sdiff_subset.trans hWR)) hGY hEnd ⟨X.h,X.chart.af.h_pos,R.H.injective.injOn⟩
  obtain ⟨Esl⟩:=actual_embedded_local_end_transport hW hEW X D (A.Hdiff.mono hWA)
    A.H.injective.injOn rfl ((image_mono hWA).trans A.HV)
  have hComm:∀z∈S X.h,R.Q (R.H (X.P z))=A.Q (A.H (X.P z)):=by
    intro z hz
    rw [show R.Q (R.H (X.P z))=X.P z from R.QH (hWR (X.chart.af.maps hz).1),
      show A.Q (A.H (X.P z))=X.P z from A.QH (hWA (X.chart.af.maps hz).1)]
  obtain ⟨Esg',hEq⟩:=actual_H4_projected_small_collar_real_alignment X D Do G.af Esg Esl Et Ep hComm
  exact ⟨Esg',Esl,hEq⟩

end GeneralMultibrot.ActualDLRealAttachment
