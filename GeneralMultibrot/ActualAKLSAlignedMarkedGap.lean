/- One genuine common noncontact ray locates the entire connected
punctured target phase in the same angular gap as its source.
The label is normalized by a single turn, not a presumed planar
orientation of the physical little-cycle comparison. -/
module
public import GeneralMultibrot.ActualAKLSCommonCriticalSide
public import GeneralMultibrot.ActualSatelliteChildGapAssignment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualAKLSCommonCriticalSide GeneralMultibrot.ActualAKLSRelativeCircleOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualAKLSAlignedMarkedGap
set_option maxHeartbeats 4500000

theorem actual_aligned_noncontact_mark_gap {d:ℕ}(hd:2≤d)
    {a b x y z w:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hB':B∈landingAngles d hd b y)
    {K K':Set ℂ}(hK:K⊆filledJuliaSet d a)(hK':K'⊆filledJuliaSet d b)
    (hz:z∈K\{x})(hw:w∈K'\{y})
    (hGap:K\{x}⊆gapSector hd a x A B)(hConn:IsPreconnected (K'\{y}))
    {u:ℂ}(hu:‖u‖=1)
    (hZ:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 z))
    (hW:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 w)):
    K'\{y}⊆gapSector hd b y A B:=by
  obtain ⟨T,hT,he⟩:=actual_angle_in_one_turn hu A
  have hTland:T∈landingAngles d hd a z:=by change Tendsto (rayPt _ a (phaseAngle T)) _ _;rw [he];exact hZ
  have hTland':T∈landingAngles d hd b w:=by change Tendsto (rayPt _ b (phaseAngle T)) _ _;rw [he];exact hW
  have hTneA:T≠A:=fun e=>hz.2 (tendsto_nhds_unique (e ▸ hTland) hA)
  have hTneB:T≠B:=fun e=>hz.2 (tendsto_nhds_unique (e ▸ hTland) hB)
  have hTi:T∈Ioo A (A+1):=⟨lt_of_le_of_ne hT.1 hTneA.symm,hT.2⟩
  have hTgap:T∈Ioo A B:=(actual_third_landing_gap_iff_angle hd ha (hK hz.1) hz.2 hAB hB1 hA hB hTland hTi hTneB).1 (hGap hz)
  have hwGap:w∈gapSector hd b y A B:=(actual_third_landing_gap_iff_angle hd hb (hK' hw.1) hw.2 hAB hB1 hA' hB' hTland' hTi hTneB).2 hTgap
  let G:=actualClosedRay hd b A y∪actualClosedRay hd b B y
  have hCut:CutTopology.Line (filledJuliaSet d b) G y:=actual_closed_pair_line hd hb
    (by simp only [physicalStrip_eq_angle_ray];exact hA')
    (by simp only [physicalStrip_eq_angle_ray];exact hB')
  have hKoff:K'\{y}⊆Gᶜ:=by
    intro v hv hvG
    have h:v∈filledJuliaSet d b∩G:=⟨hK' hv.1,hvG⟩
    rw [hCut.2] at h
    exact hv.2 h
  have h:=hConn.subset_connectedComponentIn hw hKoff
  change w∈connectedComponentIn Gᶜ (physicalStrip hd b (1,(A+B)/2)) at hwGap
  have hEq:=connectedComponentIn_eq hwGap
  change K'\{y}⊆connectedComponentIn Gᶜ (physicalStrip hd b (1,(A+B)/2))
  rw [hEq];exact h

end GeneralMultibrot.ActualAKLSAlignedMarkedGap
