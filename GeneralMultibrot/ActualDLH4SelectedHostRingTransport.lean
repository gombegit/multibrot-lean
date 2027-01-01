/- Actual ordinary one-hole host ring and its degree-one lift to
the original canonical target end. The chosen host is any genuine
bounded simply connected OPEN sewn host (Jordan closure unnecessary).
Its entire obstacle compact lies inside the host; the low end
filter and exact identity inclusion are derived, not supplied as
an additional marked return hypothesis. -/
module
public import GeneralMultibrot.ActualDLPrunedSewnRings
public import GeneralMultibrot.ActualLocalInnerEndTransport
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualLocalInnerEndTransport
noncomputable section
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_selected_host_ring_transport {U K Y:Set ℂ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    (hK:IsCompact K)(hKp:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKU:K⊆U)(hUY:U\K⊆Y)(hYK:Y⊆Kᶜ)
    {P θ:ℂ→ℂ}{h:ℝ}(A:UniversalEnd Y (𝓝ˢ K) θ P h):
    ∃B:RingCoordinates U K,∃R:ReflectedOrdinaryEnd B.theta B.P B.h,
      Nonempty (EndTransport B.P P id B.h h)∧U∈𝓝ˢ K∧U∩Y⊆U\K:=by
  obtain ⟨B⟩:=actual_ring_coordinates_exists hU hUs hUb hK hKp hKf hKn hKU
  obtain ⟨R⟩:=actual_ordinary_reflected_log B.exteriorPair (show U\K⊆Kᶜ from fun _ hz=>hz.2) B.chart
  have hE:Nonempty (EndTransport B.P P id B.h h):=
    actual_inner_end_transport_from_local_injectivity B.chart A differentiableOn_id
      (fun z hz=>hUY hz) (fun O hO=>B.chart.af.low O hO) ⟨B.h,B.chart.af.h_pos,injOn_id _⟩
  exact ⟨B,R,hE,hU.mem_nhdsSet.mpr hKU,fun _ hz=>⟨hz.1,hYK hz.2⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
