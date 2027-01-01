/- Actual ambient narrow-copy boundary (away from the root and a
multiplier-one marked return) forces a sewn boundary label. The
exterior approximants come from the complement of the literal raw
survivor in the same open physical wake. -/
module
public import GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraph
public import GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
public import GeneralMultibrot.ActualPrimitiveDHGraphMarkedInjective
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
public import GeneralMultibrot.ActualWakeRepellingGap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveRawExteriorSewnSequence GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
open GeneralMultibrot.ActualPrimitiveFullWakeNarrowReturn GeneralMultibrot.ActualPrimitiveNarrowConnected
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualWakeRepellingGap GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterCensus GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitivePhysicalBoundarySewnLabel
open GeneralMultibrot.ActualPrimitiveGraphBoundaryOfSewn
open GeneralMultibrot.ActualPrimitiveDHNormalizedCoefficientGraph
open GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraph GeneralMultibrot.ActualPrimitiveDHAttachedLocus
open GeneralMultibrot.ActualPrimitiveDHMarkedReturnBridge
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraphTotal
set_option maxHeartbeats 4000000

theorem actual_primitive_ambient_boundary_graph_total {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x rRoot:ℂ}(ha:a∈multibrotSet d)(hx:ExactPeriodicPoint d a x p)
    (hRep:1<‖cycleMultiplier d a x p‖)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p≤j)
    (hMin:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
      β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B)
    (hrA:PeriodicLanded E rRoot (phaseAngle A))(hrB:PeriodicLanded E rRoot (phaseAngle B))
    (haW:a∈Wake E A B rRoot (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A rRoot∪actualClosedParameterRay E B rRoot
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d p⊆repellingColandingLocus d hd p (phaseAngle A) (phaseAngle B))
    (hRoot:∃N:ℕ,0<N∧∃b:ℂ,orbitPoint d rRoot b N=b∧cycleMultiplier d rRoot b N=1)
    {c₀ b₀:ℂ}(hc₀:c₀∈frontier (actualNarrowCopy hd E p A B rRoot))
    (hcNe:c₀≠rRoot)(hcPar:c₀∉parabolicReturnParameters d p)
    (hGraph:coefficientGraph (p:=p) hd A B c₀ b₀):
    b₀∈frontier (multibrotSet d):=by
  obtain ⟨hN,_⟩:=actual_primitive_narrow_copy_connected hd E hE ha hx hRep hAB hB1 hA hB
    hAP hBP hAM hMin hEx hrA hrB haW hW hRoot
  have hcN:c₀∈actualNarrowCopy hd E p A B rRoot:=by
    simpa only[hN.isClosed.closure_eq] using frontier_subset_closure hc₀
  have hcT:c₀∈actualDHAttached (p:=p) hd a x A B:=by
    rw[actual_DH_attached_in_wake_eq_narrow_puncture hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW]
    exact ⟨hcN,hcNe⟩
  obtain ⟨q,hq,hqRep,hqA,hqB,hSame,R₀,hqR,hDis,hFill,hDegree,hModel⟩:=
    actual_DH_literal_survivor_marked_return hd hp E hE ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx
      hrA hrB haW hW c₀ hcT
  have hp0:0<p:=by omega
  obtain ⟨D₁,D₂,ω,hω,hPow⟩:=actual_little_return_disk_power hd hp0 R₀.L R₀.component R₀.connected R₀.bounded R₀.full R₀.skip R₀.zero
  have h0U:(0:ℂ)∈R₀.L.U:=littleFill_subset_U R₀.L R₀.zero
  obtain ⟨x,hxClosure,hmax⟩:=R₀.L.compactClosure.exists_isMaxOn ⟨0,subset_closure h0U⟩
    (D₂.ψd.continuousOn.norm.mono R₀.L.closureIn)
  let ρ₀:=‖D₂.ψ x‖
  have hρ₀:ρ₀<1:=mem_ball_zero_iff.1 (D₂.ψb.mapsTo (R₀.L.closureIn hxClosure))
  have hρ₀n:0≤ρ₀:=norm_nonneg _
  have hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀:=fun z hz=>hmax hz
  have hCont:Continuous (fun s:ℝ=>s^d):=by fun_prop
  have hNearS:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),ρ₀<s^d:=(hCont.continuousAt.eventually
    (Ioi_mem_nhds (show ρ₀<(1:ℝ)^d by simpa using hρ₀))).filter_mono nhdsWithin_le_nhds
  have hRad:∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),s∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  obtain ⟨s,hs,hsPow⟩:=(hRad.and hNearS).exists
  let ρ:ℝ:=(ρ₀+s^d)/2
  have hρ:ρ₀<ρ:=by dsimp[ρ];linarith
  have hρs:ρ<s^d:=by dsimp[ρ];linarith
  have hρ0:0<ρ:=hρ₀n.trans_lt hρ
  let r:ℝ:=(1/s+1)/2
  have hr:1<r:=by
    have h:1<1/s:=(lt_div_iff₀ hs.1).2 (by simpa only [one_mul] using hs.2)
    dsimp[r];linarith
  have hsr:s*r<1:=by
    dsimp[r]
    rw[show s*((1/s+1)/2)=(1+s)/2 by field_simp [hs.1.ne'] <;> ring]
    linarith[hs.2]
  exact actual_primitive_ambient_boundary_graph hd E hE ha hx hRep hAB hB1 hA hB hAP hBP
    hAM hMin hEx hrA hrB haW hW hRoot hc₀ hcNe hcPar R₀ hqR hqA hFill hGraph
    D₁ D₂ hω hPow hs hr hsr hρ hρ0 hρs hBound

end GeneralMultibrot.ActualPrimitiveAmbientBoundaryGraphTotal
