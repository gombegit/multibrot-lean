/- Every physical center base vertex of a genuine named satellite
attachment has exact old period: no additional frame-geometry premise. -/
module
public import GeneralMultibrot.UnboundedActualUniformSatelliteFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualFrameContactPeriod
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualCenterFrame UnboundedCenterIntegerIndex
open CenterContactDynamics CenterContactClassification ActualSatelliteContactMarkMatching
open ActualShortestPortraitSector ActualParameterBoettcher ActualDynamicalBoettcher ParameterRaysCore
variable [Deg : CuspDegree]
set_option maxHeartbeats 700000

theorem actual_named_frame_contact_period {C : ℝ} (F : Frame C) (E : ExteriorData Deg.d)
    (hE : ∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {c r b : ℂ} (hc : IsCenter Deg.d c F.n)
    (hr : r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hb : ExactPeriodicPoint Deg.d r b F.nm)
    (hPrim : IsPrimitiveRoot (cycleMultiplier Deg.d r b F.nm) F.k)
    (hContacts : ∀ i : ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i)) :
    ∀ i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm := by
  have hC : (phaseContacts Deg.d c F.n 0).Nonempty := ⟨F.P 0 0,by simpa [idx] using hContacts 0⟩
  have hN : F.n=F.nm*F.k := Nat.mul_comm _ _
  have hc' : IsCenter Deg.d c (F.nm*F.k) := hN ▸ hc
  have hC' : (phaseContacts Deg.d c (F.nm*F.k) 0).Nonempty := hN ▸ hC
  obtain ⟨q,hq,hqp,_⟩ := actual_satellite_center_physical_parent_match Deg.hd F.two_le E hE hc' hC' hr hb hPrim
  obtain ⟨q₀,g,hq₀,hg,hgN,hRep,hQ,_⟩ := actual_center_contact_classification Deg.hd hc' hC'
  have hqEq : q=orbitPoint Deg.d c q₀ 1 := mem_singleton_iff.1 (hQ 1 ▸ hq)
  have hP := exact_periodic_shift hq₀ 1
  rw [←hqEq] at hP
  have hgEq : g=F.nm := hP.2.symm.trans hqp.2
  intro i
  have hi := hContacts i
  rw [hN,hQ] at hi
  have hEq : F.P i 0=orbitPoint Deg.d c q₀ (idx F.n i) := mem_singleton_iff.1 (by simpa [hN] using hi)
  rw [hEq]
  exact hgEq ▸ exact_periodic_shift hq₀ _

end GeneralMultibrot.UnboundedActualFrameContactPeriod
