/- Actual ambient narrow-copy boundary (away from the root and a
multiplier-one marked return) forces a sewn boundary label. The
exterior approximants come from the complement of the literal raw
survivor in the same open physical wake. -/
module
public import GeneralMultibrot.ActualPrimitiveRawExteriorSewnSequence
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
open GeneralMultibrot.ActualCFreeGapPullback (gapSector)
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualPrimitivePhysicalBoundarySewnLabel
set_option maxHeartbeats 4000000

theorem actual_physical_boundary_exterior_sequence {d:ℕ}(hd:2≤d)
    {N W:Set ℂ}(hN:IsClosed N)(hW:IsOpen W){c₀:ℂ}(hc:c₀∈frontier N)(hcW:c₀∈W):
    ∃c:ℕ→ℂ,(∀j,c j∉N)∧(∀j,c j∈W)∧
      (∀j,Injective (criticalOrbit d (c j)))∧Tendsto c atTop (𝓝 c₀):=by
  have hD:Dense (repeatingCriticalExceptional d)ᶜ:=
    (repeatingCriticalExceptional_countable hd).dense_compl ℝ
  have hcCl:c₀∈closure Nᶜ:=by rw [frontier_eq_closure_inter_closure] at hc;exact hc.2
  have hCl:c₀∈closure ((Nᶜ∩W)∩(repeatingCriticalExceptional d)ᶜ):=by
    apply _root_.mem_closure_iff.2
    intro O hO hcO
    obtain ⟨x,hx,hxN⟩:=_root_.mem_closure_iff.1 hcCl (O∩W) (hO.inter hW) ⟨hcO,hcW⟩
    have hOpen:IsOpen ((O∩W)∩Nᶜ):=(hO.inter hW).inter hN.isOpen_compl
    obtain ⟨y,hy,hyE⟩:=_root_.mem_closure_iff.1 (hD x) _ hOpen ⟨hx,hxN⟩
    exact ⟨y,hy.1.1,⟨hy.2,hy.1.2⟩,hyE⟩
  obtain ⟨c,hcMem,hcLim⟩:=mem_closure_iff_seq_limit.1 hCl
  refine ⟨c,fun j=>(hcMem j).1.1,fun j=>(hcMem j).1.2,?_,hcLim⟩
  intro j
  exact not_not.mp (show ¬¬Injective (criticalOrbit d (c j)) from (hcMem j).2)

theorem actual_primitive_ambient_boundary_sewn_label {d p:ℕ}(hd:2≤d)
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
    {c₀ q₀:ℂ}(hc₀:c₀∈frontier (actualNarrowCopy hd E p A B rRoot))
    (hcNe:c₀≠rRoot)(hcPar:c₀∉parabolicReturnParameters d p)
    (R₀:MarkedReturnData d p c₀)
    (hq₀:q₀∈criticalIter d c₀ ''littleFill R₀.L)
    (hqA:A∈landingAngles d hd c₀ q₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) p)=ω*w^d)
    {s r ρ₀ ρ:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)
    (hBound:∀w∈closure R₀.L.U,‖D₂.ψ w‖≤ρ₀):
    let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
    ∃(k:ℝ)(«λ» α:ℂ)(Q₀:SewnFor d m₀ s ρ k ω «λ» α),
      0≤k∧k<1∧α≠0∧α^(d-1)=«λ»∧Q₀.D.c∈frontier (multibrotSet d):=by
  have hp:0<p:=hx.1
  obtain ⟨hN,_⟩:=actual_primitive_narrow_copy_connected hd E hE ha hx hRep hAB hB1 hA hB
    hAP hBP hAM hMin hEx hrA hrB haW hW hRoot
  have hcN:c₀∈actualNarrowCopy hd E p A B rRoot:=by
    simpa only [hN.isClosed.closure_eq] using frontier_subset_closure hc₀
  have hcW:c₀∈Wake E A B rRoot (parameterStrip E (1,(A+B)/2)):=(hcN.2.resolve_left hcNe).1
  have hLine:CutTopology.Line (multibrotSet d) (Cut E A B rRoot) rRoot:=by
    unfold Cut
    rw[completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA.2.2 hrB.2.2
  have hWO:IsOpen (Wake E A B rRoot (parameterStrip E (1,(A+B)/2))):=hLine.1.isOpen_compl.connectedComponentIn
  have hD₀:c₀∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle A) p:=
    (hW ⟨hcW,hcPar⟩).1
  let D:=LandingDomain d (fun p=>globalPhi d hd p.1 p.2) (phaseAngle A) p
  have hDo:IsOpen D:=actual_landingDomain_open hd E hE (norm_phaseAngle A) hp hAP
  obtain ⟨c,hOut,hWakeD,hInj,hcLim⟩:=actual_physical_boundary_exterior_sequence hd hN.isClosed
    (hWO.inter hDo) hc₀ ⟨hcW,hD₀⟩
  obtain ⟨Y,hY,hYS⟩:=analytic_periodic_landing_actual hd E hE (norm_phaseAngle A) hp hAP
  let z:ℂ→ℂ:=fun v=>orbitPoint d v (Y v) (p-1)
  have hz:ContinuousAt z c₀:=(continuous_orbitPoint_joint d (p-1)).continuousAt.comp
    (continuous_id.continuousAt.prodMk ((hY c₀ hD₀).continuousAt))
  have hSame(v:ℂ)(hv:v∈multibrotSet d)(hvD:v∈D){q:ℂ}(hq:A∈landingAngles d hd v q):Y v=q:=by
    have hL: Tendsto (fun t=>rayPt (fun p=>globalChi d hd p.1 p.2) v (phaseAngle A) t) (𝓝[>]0) (𝓝 (Y v)):=by
      have hRay := (hYS v hvD).2.2
      rw [show actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) v (phaseAngle A) p =
        rayPt (fun p=>globalChi d hd p.1 p.2) v (phaseAngle A) by funext t;rw [actualPeriodicRay,dite_eq_left hv]] at hRay
      exact hRay
    exact tendsto_nhds_unique hL hq
  have hz₀:z c₀∈littleFill R₀.L:=by
    obtain ⟨w,hw,hwq⟩:=hq₀
    have he:z c₀=((criticalIter d c₀)^[p]) w:=by
      dsimp[z]
      rw[hSame c₀ hcN.1 hD₀ hqA,←hwq]
      change ((criticalIter d c₀)^[p-1]) (criticalIter d c₀ w)=_
      rw[←iterate_succ_apply,show (p-1).succ=p by omega]
    rw[he]
    exact littleFill_return_invariant R₀.L hw
  have hMark:∀j,c j∈multibrotSet d→
      let q:=criticalIter d (c j) (z (c j))
      (criticalIter d (c j))^[p] (z (c j))=z (c j)∧
      (criticalIter d (c j))^[p] q=q∧A∈landingAngles d hd (c j) q∧
      B∈landingAngles d hd (c j) q∧c j∈gapSector hd (c j) q A B:=by
    intro j hj
    have hjD:(c j)∈D:=(hWakeD j).2
    have hjW:=(hWakeD j).1
    obtain ⟨y,hy,hyRep,hyA,hyB,_,hyGap,_,_⟩:=actual_wake_primitive_characteristic_full hd E hE
      ha hx hRep hAB hB1 hA hB hAP hBP hAM hMin hEx hrA hrB haW hW hj hjW
    have hEq:Y (c j)=y:=hSame _ hj hjD hyA
    have hFix:((criticalIter d (c j))^[p]) (Y (c j))=Y (c j):=(hYS _ hjD).1.2
    have hzFix:((criticalIter d (c j))^[p]) (z (c j))=z (c j):=by
      change ((criticalIter d (c j))^[p]) (((criticalIter d (c j))^[p-1]) (Y (c j)))=_
      rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply,hFix]
      rfl
    have hqEq:criticalIter d (c j) (z (c j))=Y (c j):=by
      change criticalIter d (c j) (((criticalIter d (c j))^[p-1]) (Y (c j)))=_
      rw[←iterate_succ_apply' (criticalIter d (c j)) (p-1),show (p-1).succ=p by omega,hFix]
    dsimp only
    rw[hqEq]
    rw[hEq] at hFix ⊢
    exact ⟨hzFix,hFix,hyA,hyB,hyGap⟩
  exact actual_raw_exterior_sewn_sequence hd hp E hAB hB1 hAP hcLim hOut
    (fun j=>(hWakeD j).1) hInj R₀ hz hz₀ hMark D₁ D₂ hω hPow hs hr hsr hρ hρ0 hρs hBound

end GeneralMultibrot.ActualPrimitivePhysicalBoundarySewnLabel
