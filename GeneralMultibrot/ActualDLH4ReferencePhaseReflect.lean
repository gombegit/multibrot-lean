/- Reflect the actual sewn zero-tip ordinary limit through the
same degree-one embedded local cap transport, recovering the
physical original source ordinary direction. The chosen eta and
x are real marks of the same local sheet; equality of circular
phases is used only after exact integer deck reflection. -/
module
public import GeneralMultibrot.ActualDLH4ReferencePhaseTransport
public import GeneralMultibrot.ActualDLH4PhysicalMarkerReturnPhase
@[expose] public section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1350000

theorem actual_H4_reference_phase_reflect_local {U K V T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(D:RingCoordinates V T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    {f:ℂ→ℂ}(E:EndTransport A.P D.P f A.h D.h)
    {p q:ℂ}(Γ:Path p q)(hp:p∈K)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K)
    {x:ℝ}(hOrd:Tendsto (D.theta∘f∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (E.k x)))):
    Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)):=by
  obtain ⟨u,hu,hL⟩:=actual_completed_gap_start_phase A.exteriorPair hK Γ hp (fun t ht=>(hΓ t ht).2)
  obtain ⟨y,hy⟩:=RA.axisPhase_onto_sphere hu
  have hY:Tendsto (A.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase y)):=hy.symm ▸ hL
  have hD:=actual_H4_reference_phase_through_local_transport hU hK A D RA RD E Γ hΓ hY
  have hEq:RD.axisPhase (E.k y)=RD.axisPhase (E.k x):=tendsto_nhds_unique hD hOrd
  obtain ⟨n,hn⟩:=actual_H4_marker_return_congruent RD E.km E.kp hEq
  rw [hn,RA.axisPhase_period]
  exact hY

end GeneralMultibrot.ActualDLRealAttachment
