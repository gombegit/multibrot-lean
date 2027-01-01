/- Exact actual ordinary reference phase transport through
the genuine small physical collar into the sewn inflated
ring. The real lower coordinate E.k x is the SAME coordinate
obtained by the true physical path lift, not an independent
choice of access at the vertex. -/
module
public import GeneralMultibrot.ActualDLH4InitialMark
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000

theorem actual_H4_reference_phase_through_local_transport {U K V T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(D:RingCoordinates V T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    {f:ℂ → ℂ}(E:EndTransport A.P D.P f A.h D.h)
    {p q:ℂ}(Γ:Path p q)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    {x:ℝ}(hOrd:Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))):
    Tendsto (D.theta∘f∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (E.k x))):=by
  have hΓm:MapsTo Γ.extend (Ioo (0:ℝ) 1) (U\K):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht
  obtain ⟨ξ,ξc,ξm,ξP,ξL⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair (hU.sdiff hK.isClosed)
    (fun _ hz=>hz.2) A.chart.af RA x Γ.continuous_extend.continuousOn hΓm hOrd
  have hEL:Tendsto (E.T∘ξ) (𝓝[>] (0:ℝ)) (𝓝[S D.h] (E.k x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨(E.low _).comp ξL,?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact E.m (ξm ht)
  have hPhase:=(actual_reflected_general_phase RD (E.k x)).comp hEL
  apply hPhase.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  change D.theta (D.P (E.T (ξ t)))=D.theta (f (Γ.extend t))
  rw [E.c _ (ξm ht),ξP _ ht]

end GeneralMultibrot.ActualDLRealAttachment
