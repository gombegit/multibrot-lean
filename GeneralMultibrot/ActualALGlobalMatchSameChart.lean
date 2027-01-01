/- Genuine complete global marked ray correspondence for ONE fixed
hybrid normalization. Eventual physical phase powers yield the true
model landing by the existing preperiodic access theorem; actual
two-sided material prevents phase collapse, and equality of finite
physical ray cardinalities then gives complete target exhaustion. -/
module
public import GeneralMultibrot.ActualALHybridCompleteMarks
public import GeneralMultibrot.ActualHybridPreperiodicAccess
public import GeneralMultibrot.ActualHybridAccessSeparation
public import GeneralMultibrot.ActualPairedRelativePuzzleComponents
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualHybridPreperiodicAccess
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualHybridAccessSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualPairedRelativePuzzleComponents
noncomputable section
namespace GeneralMultibrot.ActualALGlobalMatchSameChart
set_option maxHeartbeats 3000000

theorem actual_global_match_fixed_chart {d n:ℕ}(hd:2≤d)(hn:0<n){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(L:LittleReturn d c n)
    {J:ℂ≃ₜℂ}{V₀:Set ℂ}(hVo:IsOpen V₀)(hKV:littleFill L⊆V₀)(hVU:V₀⊆L.U)
    (hConj:∀z∈V₀,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {M M':Set ℂ}(hMK:M⊆littleFill L)(hMM:J '' M=M')
    (hKG:littleFill L⊆filledJuliaSet d c)
    (hF:(actualRayLandingPairs hd c M).Finite)(hF':(actualRayLandingPairs hd a M').Finite)
    (hCard:(actualRayLandingPairs hd c M).ncard=(actualRayLandingPairs hd a M').ncard)
    (hPer:∀u∈actualRayLandingPairs hd c M,∃m q:ℕ,0<q∧u.1^(d^(n*(m+q)))=u.1^(d^(n*m)))
    (hSides:∀ {z:ℂ},z∈M→∀A B:ℝ,A<B→B<A+1→
      (phaseAngle A,z)∈actualRayLandingPairs hd c M→(phaseAngle B,z)∈actualRayLandingPairs hd c M→
      let G:=actualClosedRay hd c A z∪actualClosedRay hd c B z
      let U:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
      let W:=connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
      (littleFill L∩U).Nonempty∧(littleFill L∩W).Nonempty):
    TrueGlobalMarkMatch hd c a J M M':=by
  classical
  let X:=actualRayLandingPairs hd c M
  let Y:=actualRayLandingPairs hd a M'
  have hEach(u:X):∃v:ℂ,‖v‖=1∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J u.1.2))∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u.1.1 t))) (𝓝[>] 0) (𝓝 v):=by
    obtain ⟨m,q,hq,hPer'⟩:=hPer _ u.2
    obtain ⟨p,v,hp,_,_,_,hP,_,hLand,_⟩:=hybrid_preperiodic_ray_transfer hd hn hq hc ha L
      J.continuous.continuousOn J.injective.injOn hVo hKV hVU hConj hImg
      (hMK u.2.2.1) u.2.1 hPer' u.2.2.2
    exact ⟨p,hp,hLand,hP⟩
  choose v hv hvL hvP using hEach
  let f:X → ℂ × ℂ:=fun u=>(v u,J u.1.2)
  have hMaps:∀u:X,f u∈Y:=fun u=>⟨hv u,hMM▸mem_image_of_mem J u.2.2.1,hvL u⟩
  have hInj:Injective f:=by
    intro u w he
    have hz:u.1.2=w.1.2:=J.injective (congrArg Prod.snd he)
    have hEq:v u=v w:=congrArg Prod.fst he
    by_contra hne
    have hNe:u.1.1≠w.1.1:=fun h=>hne (Subtype.ext (Prod.ext h hz))
    obtain ⟨A,B,hAB,hB1,hA,hB⟩:=distinct_phases_ordered_angles u.2.1 w.2.1 hNe
    have hPairA:(phaseAngle A,u.1.2)∈X:=by rw[hA];exact u.2
    have hPairB:(phaseAngle B,u.1.2)∈X:=by rw[hB,hz];exact w.2
    have hAr:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 u.1.2):=by
      simpa [physicalStrip_eq_angle_ray,hA] using u.2.2.2
    have hBr:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 u.1.2):=by
      rw[hz];simpa [physicalStrip_eq_angle_ray,hB] using w.2.2.2
    have hPr:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,A)))) (𝓝[>] 0) (𝓝 (v u)):=by
      simpa [physicalStrip_eq_angle_ray,hA] using hvP u
    have hQr:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,B)))) (𝓝[>] 0) (𝓝 (v w)):=by
      simpa [physicalStrip_eq_angle_ray,hB] using hvP w
    exact transferred_phases_distinct_of_two_sides hd hc ha hAB hB1 hAr hBr
      (littleFill_isCompact L) (hMK u.2.2.1) hKG isOpen_univ (subset_univ _)
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap _ hW) hImg
      (hv u) (hv w) (hvL u) hPr hQr (hSides u.2.2.1 A B hAB hB1 hPairA hPairB) hEq
  have hs:range f⊆Y:=by rintro z ⟨u,rfl⟩;exact hMaps u
  haveI:Finite X:=hF
  have hN:(range f).ncard=X.ncard:=by rw[←Nat.card_coe_set_eq,←Nat.card_coe_set_eq];exact Nat.card_congr (Equiv.ofInjective f hInj).symm
  have hE:range f=Y:=Set.eq_of_subset_of_ncard_le hs (by rw[hN,hCard]) hF'
  constructor
  · intro u hu
    let u':X:=⟨u,hu⟩
    exact ⟨f u',hMaps u',rfl,hvP u'⟩
  · intro w hw
    have hw':w∈Y:=hw
    rw[←hE] at hw'
    obtain ⟨u,hu⟩:=hw'
    exact ⟨u.1,u.2,by rw[←hu],by rw[←hu];exact hvP u⟩

end GeneralMultibrot.ActualALGlobalMatchSameChart
