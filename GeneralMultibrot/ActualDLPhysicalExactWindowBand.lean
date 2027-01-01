/- Exact original-plane real-return band theorem with no presumed
ordinary marker limits: all those limits follow from the actual
base landed ray and the same absolute endpoint return phases.
The real circumference is the true reduced local degree d^s. -/
module
public import GeneralMultibrot.ActualDLPhysicalWindowFromModel
public import GeneralMultibrot.ActualDLReturnMarkerPhase
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.CanonicalLandedArcMark
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPhysicalWindowBand
open GeneralMultibrot.ActualDLReturnMarkerPhase GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDLPhysicalWindowOrder GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLPhysicalExactWindowBand
set_option maxHeartbeats 1850000

/-- A true reduced absolute polynomial return cover on the chosen
rings places the FULL old real-coordinate band in the physical
behind window. Ordinary target direction is constructed from
the actual original base ray; no calibrated label is assumed. -/
theorem actual_exact_physical_integer_window_band {d p s M:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(hM:0<M)(hMD:2*M<d^s)
    {X L U V:Set ℂ}(hX:IsCompact X)(hXG:X⊆filledJuliaSet d c)(hL:IsCompact L)(hLG:L⊆filledJuliaSet d c)
    (hU:IsOpen U)(hXU:X⊆U)
    (A:RingCoordinates U X)(B:RingCoordinates V L)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (R:ActualWaveReturnCover A B ((criticalIter d c)^[p*s]) (d^s))
    (Base:RaySector hd c)(hBase:Base.x∈L)
    (P:Fin (d^s)→RaySector hd c)(W:RaySector hd c)
    (hPI:Injective (fun i=>(P i).x))(hP:∀i,(P i).x∈X∧Disjoint X (P i).reg∧closure (P i).reg∩X={(P i).x})
    (hPW:∀i,(P i).x≠W.x)(hW:W.x∈X)(hMat:(X∩W.reg).Nonempty∧(X∩W.opp.reg).Nonempty)
    (hAO:StrictMono (fun i=>(P i).A))(hA1:∀i,(P i).A<(P ⟨0,by omega⟩).A+1)
    (hRight:(P ⟨M,by omega⟩).A<W.B)(hLeft:W.A+1<(P ⟨d^s-M,by omega⟩).A)
    (hPower:∀i,(phaseAngle (P i).A)^(d^(p*s))=phaseAngle Base.A):
    ∃a:ℝ,Tendsto (A.theta∘completedRay hd c (P ⟨0,by omega⟩).A (P ⟨0,by omega⟩).x) (𝓝[>] 0) (𝓝 (RA.axisPhase a))∧
      Tendsto (B.theta∘completedRay hd c Base.A Base.x) (𝓝[>] 0) (𝓝 (RB.axisPhase (R.ν a)))∧
      ∀x:ℝ,|R.ν x-R.ν a|≤M→
        ∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (RA.axisPhase x))→
          (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W.reg:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,Base.A)) (𝓝[>] 0) (𝓝 Base.x):=by simp only[physicalStrip_eq_angle_ray];exact Base.Al
  obtain ⟨u,hu,hLim,_⟩:=actual_landed_arc_direction B.exteriorPair hL (completedRay_continuous hd hc hAL)
    (by simpa[completedRay,extendLanding] using hBase) (physical_ray_outside_compact hc hLG hAL)
  have hNear:∀i,∀ᶠ t in 𝓝[>] (0:ℝ),completedRay hd c (P i).A (P i).x t∈U\X:=
    fun i=>actual_completed_ray_near_collar hc hXG hU hXU (P i) (hP i).1
  have hTarget:∀i,Tendsto (B.theta∘((criticalIter d c)^[p*s])∘completedRay hd c (P i).A (P i).x) (𝓝[>] 0) (𝓝 u):=
    fun i=>actual_return_marker_target_limit hc Base (P i) (hPower i) hLim
  obtain ⟨a,ha,hua,hBand⟩:=actual_physical_window_from_return_markers (Y':=V\L) hc hM hMD hX hXG
    A.exteriorPair B.exteriorPair (show U\X⊆Xᶜ from fun _ hz=>hz.2) A.chart.af RA RB R.Fm R.Fe R.νm R.νp R.νL
    P W hPI hP hPW hW hMat hAO hA1 hRight hLeft hNear hTarget
  exact ⟨a,ha,hua ▸ hLim,hBand⟩

end GeneralMultibrot.ActualDLPhysicalExactWindowBand
