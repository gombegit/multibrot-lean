/- Exact physical comparison of the closed attached-return puzzle
criterion of Dudko Definition 5.2.1 with the original compact
narrow survivor locus. This is a locus-identification theorem;
it does not import or assert the tuning-homeomorphism theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveDHAttachedDegree
public import GeneralMultibrot.ActualPrimitiveNormalizedExternalMark
public import GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
public import GeneralMultibrot.ActualPrimitiveAllCopyReturns
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPrimitiveAllCopyReturns
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveCharacteristicZeroSeparation GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualPrimitiveDHAttachedLocus GeneralMultibrot.ActualPrimitiveDHAttachedDegree
open GeneralMultibrot.ActualPrimitiveNormalizedExternalMark GeneralMultibrot.ActualPrimitiveExactCentralRawSurvivor
open MeasureTheory
namespace GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
set_option maxHeartbeats 3500000

/-- All actual normalized model fields refer to the same central
return and the same original characteristic ray. -/
structure ActualNormalizedMarkedModel {d p:ℕ}(hd:2≤d){c y:ℂ}
    (R:MarkedReturnData d p c)(A:ℝ) where
  a : ℂ
  J : ℂ→ℂ
  V0 : Set ℂ
  aM : a∈multibrotSet d
  J0 : J 0=0
  Jc : ContinuousOn J R.L.V
  Ji : InjOn J R.L.V
  V0open : IsOpen V0
  fillV0 : littleFill R.L⊆V0
  V0U : V0⊆R.L.U
  conjugacy : ∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z)
  filled_image : J ''littleFill R.L=filledJuliaSet d a
  ae_holo : ∀ᵐ z∂volume,z∈littleFill R.L→DifferentiableAt ℂ J z
  s : ℝ
  ρ : ℝ→ℝ
  H : ℝ→ℝ→ℂ
  spos : 0<s
  ρlim : Tendsto ρ (𝓝[>]0) (𝓝[>]0)
  mark_landing : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a 1) (𝓝[>]0)
      (𝓝 (J ((criticalIter d c)^[p-1] y)))
  Hcont : ContinuousOn (fun p:ℝ×ℝ=>H p.1 p.2) (Ioo 0 s×ˢ Icc 0 1)
  Hend : ∀t∈Ioo 0 s,0<ρ t∧
      H t 0=J (rayPt (fun p=>globalChi d hd p.1 p.2) c ((phaseAngle A)^(d^(p-1))) t)∧
      H t 1=rayPt (fun p=>globalChi d hd p.1 p.2) a 1 (ρ t)
  Hout : ∀t∈Ioo 0 s,∀v∈Icc (0:ℝ) 1,H t v∉filledJuliaSet d a
  Hlim : TendstoUniformlyOn H (fun _=>J ((criticalIter d c)^[p-1] y)) (𝓝[>]0) (Icc 0 1)

/-- For each literal DH survivor parameter, recover the same actual
central little fill, its full primitive disjoint phase cycle, its
degree-d attached raw return, and its normalized external model. -/
theorem actual_DH_literal_survivor_marked_return {d p:ℕ}(hd:2≤d)(hp:2≤p)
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
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B)):
    ∀c∈actualDHAttached (p:=p) hd a x A B,
    ∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a x j)=landingAngles d hd c (orbitPoint d c y j))∧
      ∃R:MarkedReturnData d p c,
        y∈criticalIter d c ''littleFill R.L∧
        (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
          ((criticalIter d c)^[j] ''littleFill R.L))∧
        littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}∧
        (let S:=sectorBelow hd c A B 1 y
         let W:=narrowPuzzle hd c p A B
         (∀w∈S,w≠c→Nat.card {z:ℂ//z∈W∧(criticalIter d c)^[p] z=w}=d)∧
         (∃!z:ℂ,z∈W∧(criticalIter d c)^[p] z=c))∧
        Nonempty (ActualNormalizedMarkedModel (y:=y) hd R A):=by
  intro c hc
  have hN:=actual_DH_attached_in_wake_eq_narrow_puncture hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW
  have hcN:c∈actualNarrowCopy hd E p A B r\{r}:=hN ▸ hc
  obtain ⟨y,hy,hRepY,hyA,hyB,hSame,R,hYR,hcR,hDis,hFill⟩:=
    actual_wake_primitive_narrow_copy_exact_central_raw_returns hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW c hcN.1 hcN.2
  have hcW:=(hcN.1.2.resolve_left hcN.2).1
  obtain ⟨v,hv,hvRep,hvA,hvB,hSame',hcS',hEx',hAvoid'⟩:=
    GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn.actual_wake_primitive_characteristic_full hd E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW hcN.1.1 hcW
  have hev:y=v:=tendsto_nhds_unique hyA hvA
  have hcS:c∈gapSector hd c y A B:=hev.symm ▸ hcS'
  have hExY:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo A B:=hev.symm ▸ hEx'
  have hAvoidY:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y A B):=hev.symm ▸ hAvoid'
  let z:=narrowSample hd c p A B
  let S:=sectorBelow hd c A B 1 y
  have hz:(criticalIter d c)^[p] z∈S:=
    actual_narrow_sample_in_raw_source hd hcN.1.1 hAB hB1 hyA hyB hAP
  have hContact:y∈closure (connectedComponentIn (((criticalIter d c)^[p])⁻¹' S) z):=
    actual_narrow_sample_contacts_mark hd hcN.1.1 hAB hB1 one_pos hyA hyB hAP (mem_connectedComponentIn hz)
  have hTail:=actual_attached_DH_tail_bijective hd hy.1 hcN.1.1 hAB hB1 hyA hyB hAP hAM hy.periodic.2 hRepY
    hcS hExY hAvoidY hz hContact
  have hRaw:narrowPuzzle hd c p A B=connectedComponentIn (((criticalIter d c)^[p])⁻¹' S) z:=
    actual_narrow_puzzle_eq_raw_component hd hcN.1.1 hAB hB1 hyA hyB hAP
  have hTail':BijOn ((criticalIter d c)^[p-1]) (narrowPuzzle hd c p A B) ((criticalIter d c)⁻¹' S):=by
    rw[hRaw];exact hTail
  have hcS1:c∈S:=by
    refine ⟨hcS,?_⟩
    change greenPotential d c c<1
    have h0:=greenPotential_step d hd c 0
    rw[criticalIter_zero (by omega:d>0),greenPotential_zero_of_mem hd hcN.1.1,mul_zero] at h0
    rw[h0];norm_num
  obtain ⟨a',J,V0,ha',hJ0,hJc,hJi,hVo,hKV,hVU,hConj,hImage,hAE,s,ρ,H,hs,hρ,hLand,hHc,hHE,hHO,hHU⟩:=
    actual_marked_return_normalized_model_access hd hy.1 hcN.1.1 R.L R.component R.connected R.bounded R.full R.skip R.zero hYR hyA hAP
  refine ⟨y,hy,hRepY,hyA,hyB,hSame,R,hYR,hDis,hFill,?_,?_⟩
  · exact ⟨fun w hw hwc=>actual_DH_degree_from_tail hd hy.1 hTail' hw hwc,
      actual_DH_critical_fiber_unique hd hy.1 hTail' hcS1⟩
  · exact ⟨⟨a',J,V0,ha',hJ0,hJc,hJi,hVo,hKV,hVU,hConj,hImage,hAE,s,ρ,H,hs,hρ,hLand,hHc,hHE,hHO,hHU⟩⟩

end GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
