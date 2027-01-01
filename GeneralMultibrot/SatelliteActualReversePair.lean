/- The reverse actual pair-length passage for the genuine satellite
parent: replace by a true projected cover geodesic in the same
relative homotopy class, use the actual center start and Hempel bound. -/
module
public import GeneralMultibrot.SatelliteCoverGeodesic
public import GeneralMultibrot.SatelliteReversePhysicalLength
public import GeneralMultibrot.SatelliteActualReferencePath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal unitInterval UpperHalfPlane
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.SatelliteReversePhysicalLength GeneralMultibrot.SatelliteHempelDensity
open GeneralMultibrot.SatelliteCoverGeodesic GeneralMultibrot.SatelliteActualReferencePath
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualHalfplaneMaps GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteActualReversePair
set_option maxHeartbeats 3200000

/-- The actual geometric logarithmic start, available at every
satellite parent, implies the exponentially bounded physical short
representative of any actual cover-based PairLen bound. -/
theorem actual_reverse_pair_short {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c)
    (ht:∃i:ℕ,0 < i ∧ i < p ∧(closure (fatouComponent d c 0)∩
      closure (fatouComponent d c (orbitPoint d c 0 i))).Nonempty)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀z∈H,‖A z‖<1)
    (hAe:∀z∈H,Q (A z)=G.H 0 (exp (-z)))
    {α θ s:ℝ} {L:ℝ→ℂ} (hL:End d hd c Q A α θ L)
    (R:Path (G.H 0 (phaseAngle α)) (dynamicalDepthPoint d hd c θ s))
    (hR:∀t:I,0<t→R t=dynamicalDepthPoint d hd c θ (s-Real.log t/Real.log d))
    {K:ℝ} (hK:0≤K) (hLen:PairLen d p c G Q A α L s K):
    Short (centerMarks d c)ᶜ (ed (centerMarks d c))
      (((actual_phase_jordan G hc.periodic.1).rad (q:=1/2) (by norm_num) (by norm_num)
        (norm_phaseAngle α)).trans R) ((A0+8)*Real.exp (2*(K+1))):=by
  letI:DynamicsDegree:=⟨d,hd⟩
  let a:=A ((Real.log 2:ℂ)+angleLog α)
  let b:=L s
  let β:=(((actual_phase_jordan G hc.periodic.1).rad (q:=1/2) (by norm_num) (by norm_num)
        (norm_phaseAngle α)).trans R)
  have hX:IsOpen (centerMarks d c)ᶜ:=(centerMarks_finite hc).isClosed.isOpen_compl
  obtain ⟨η,hη,hP⟩:=actual_reference_lift hd G hc.periodic.1 hAc hAm hAe hL R hR
  have ha:‖a‖<1:=by have h:=hη 0;rwa [η.source,mem_ball1] at h
  have hb:‖b‖<1:=by have h:=hη 1;rwa [η.target,mem_ball1] at h
  obtain ⟨ω,hω,_⟩:=hLen (K+1) (by linarith)
  have hW:=eVariationOn.edist_le ω (s:=Set.univ) (x:=0) (y:=1) (mem_univ _) (mem_univ _)
  rw [ω.source,ω.target,edist_dist,dd_toHp ha hb] at hW
  have hD:dd a b≤K+1:=(ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (hW.trans hω)
  have hS:=actual_projected_geodesic_short hX hQ η hη hP
  obtain ⟨γ,hγ,hHom,hgLen⟩:=hS
  have hD0:=dd_nonneg ha hb
  have hWf:=centerMarks_finite hc
  have hWn:(centerMarks d c).Nonempty:=⟨0,0,by simp [orbitPoint]⟩
  have hstart:St (centerMarks d c) 8 (γ.extend 0):=by
    rw [γ.extend_zero]
    apply actual_satellite_start hd hc G ht
    rw [norm_mul,Complex.norm_real,norm_phaseAngle,Real.norm_of_nonneg (by norm_num:0≤(1:ℝ)/2),mul_one]
  refine ⟨γ,hγ,hHom,?_⟩
  have hh:=W_length actual_hempel hWf hWn (C:=8) (by norm_num) hγ
    (fun t=>extend_mem hHom.right t) hstart hD0 hgLen
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  linarith [A0_pos]
end GeneralMultibrot.SatelliteActualReversePair
