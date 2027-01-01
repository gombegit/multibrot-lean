/- Exact primitive punctured-copy caller for the same original
normalized exterior chart, true defining center, and actual
characteristic wake. The previous actual primitive connectivity
wrapper is preserved and strengthened by the no-decoration
compact connector theorem. -/
module
public import GeneralMultibrot.ActualNoDecorationPuncturedLimbConnectors
public import GeneralMultibrot.ActualPrimitiveOffrootSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationPuncturedLimbConnectors
open GeneralMultibrot.ActualPrimitiveOffrootSeed GeneralMultibrot.ActualPrimitiveNarrowConnected
open GeneralMultibrot.ActualNarrowExteriorChartAgreement GeneralMultibrot.ActualNarrowGateCore
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualParameterSectorSeparation (actualClosedParameterRay)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualPrimitivePuncturedSeedFromNoDecoration
set_option maxHeartbeats 4000000

theorem actual_primitive_narrow_copy_punctured_connected {d p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    (hp:2≤p)(haCenter:IsCenter d a p)(haN:a∈actualNarrowCopy hd E p A B r\{r})
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hPar:r∈parabolicReturnParameters d p):
    IsConnected (actualNarrowCopy hd E p A B r\{r}):=by
  let E':=canonicalExteriorData d hd
  have hE':∀c,E'.chart c=parameterPhi d hd c:=canonicalExteriorData_eq d hd
  have hA':Tendsto (ParameterRaysCore.rayPt E' (phaseAngle A)) (𝓝[>]0) (𝓝 r):=by
    apply hrA.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle A) ht
  have hB':Tendsto (ParameterRaysCore.rayPt E' (phaseAngle B)) (𝓝[>]0) (𝓝 r):=by
    apply hrB.2.2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_exterior_ray_data_agree hd E E' hE hE' (norm_phaseAngle B) ht
  have hWake:Wake E A B r (parameterStrip E (1,(A+B)/2))=
      Wake E' A B r (parameterStrip E' (1,(A+B)/2)):=by
    unfold Wake Cut
    rw [actual_closed_ray_data_agree hd E E' hE hE' A r,
      actual_closed_ray_data_agree hd E E' hE hE' B r,
      actual_parameter_strip_data_agree hd E E' hE hE' (t:=1) (θ:=(A+B)/2) one_pos]
  have hn:0 < p:=hx.1
  have hGate:∀c∈multibrotSet d,c∈Wake E' A B r (parameterStrip E' (1,(A+B)/2))→
      ∃y:ℂ,∃P V:Set ℂ,Gate (n:=p) hd c y A B 1 P V∧1 < ‖cycleMultiplier d c y p‖:=by
    intro c hc hcW
    obtain ⟨y,hy,hyRep,hyA,hyB,hSame,hcS,hyEx,hyAvoid⟩:=
      GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn.actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW hc (hWake.symm ▸ hcW)
    have hFix:orbitPoint d c y p=y:=hy.periodic.2
    have hRepN:1 < ‖cycleMultiplier d c y p‖:=hyRep
    obtain ⟨P,V,G⟩:=actual_gate_exists hd hn hc hAB hB1 one_pos hyA hyB hAP hAM hFix hRepN hcS hyEx hyAvoid
    exact ⟨y,P,V,G,hRepN⟩
  have haW':a∈Wake E' A B r (parameterStrip E' (1,(A+B)/2)):=hWake ▸ haW
  obtain ⟨y,P,V,G₀,_⟩:=hGate a ha haW'
  have hφA:phaseAngle ((d:ℝ)^p*A)=phaseAngle A:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hAP
  have hφB:phaseAngle ((d:ℝ)^p*B)=phaseAngle B:=by rw [←Nat.cast_pow,phaseAngle_pow];exact hBP
  obtain ⟨jA,hjA⟩:=phaseAngle_eq_iff.1 hφA
  obtain ⟨jB,hjB⟩:=phaseAngle_eq_iff.1 hφB
  have haN':a∈actualNarrowCopy hd E' p A B r\{r}:=by
    rwa[←actual_narrow_locus_data_agree hd E E' hE hE' p A B r]
  have h:=actual_punctured_canonical_narrow_copy_connected hd hp haCenter G₀ hr hPar hAB hB1 hAP hBP hA' hB'
    haW' hGate hjA hjB haN'
  rw [actual_narrow_locus_data_agree hd E E' hE hE' p A B r]
  exact h


theorem actual_punctured_primitive_copy_core_link_from_center_data {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x r:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1 < ‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A < B)(hB1:B < A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α < β→β < α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E r (phaseAngle A))(hrB:PeriodicLanded E r (phaseAngle B))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)) 
    (haN:a∈actualNarrowCopy hd E p A B r\{r})(haCenter:IsCenter d a p)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hPar:r∈parabolicReturnParameters d p):
    ∀c∈actualNarrowCopy hd E p A B r,c≠r→
      ∃R:MarkedReturnData d p c,
        littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}∧
        (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L) ((criticalIter d c)^[j] ''littleFill R.L))∧
        ∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p c V a:=by
  have hConn:=(actual_primitive_narrow_copy_punctured_connected hd E hE ha hx hRep hAB hB1 hA hB hAP hBP
    hAM hMin hEx hrA hrB haW hW hp haCenter haN hr hPar).isPreconnected
  exact actual_punctured_primitive_copy_core_link hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM
    hMin hEx hrA hrB haW hW haN haCenter hConn

end GeneralMultibrot.ActualPrimitivePuncturedSeedFromNoDecoration
