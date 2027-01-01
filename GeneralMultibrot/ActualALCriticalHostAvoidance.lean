/- Actual AL6.3 critical inverse host: the selected forbidden
periodic vertical may attach to this host, or to a completely
different physical host. In the latter case shrink the whole
one-hole domain off its closed trace and use the true nonrotated
divider ray solely as auxiliary fan mark. Thus every actual
attached fan has a legal local avoiding geometry, even in a
foreign host. -/
module
public import GeneralMultibrot.ActualALRelativeFanTipAvoid
public import GeneralMultibrot.ActualALRelativeFanDummyAccess
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain
public import GeneralMultibrot.ActualALInvariantInternalAllCases

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualALRelativeFanTipAvoid
open GeneralMultibrot.ActualALRelativeFanDummyAccess GeneralMultibrot.ActualALRelativeFanCertifiedMark
open GeneralMultibrot.ActualALRelativeFanCensus GeneralMultibrot.ActualALInverseBushExhaustion
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualALCriticalHostAvoidance
set_option maxHeartbeats 2800000

theorem actual_AL_critical_host_avoiding {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A B:ℝ}(hGap₀:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k → (phaseAngle A)^(d^k)=phaseAngle A → p*q≤k)
    (hcS:c∈inside hd c y A B)
    {M V Y Z Periodic:Set ℂ}{η:ℝ→ℂ}(hV:IsOpen V)(hVb:IsBounded V)(hη:Continuous η)
    {ψ ξ P₁:ℂ→ℂ}{h:ℝ}(Ref:ReflectedOrdinaryEnd ξ P₁ h):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
    let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
    let a:=f^[p-1] y
    let K:=bush Q
    let E:=f⁻¹' bush P
    let D:=Y\(η '' Icc 0 1)
    IsCompact E→IsPreconnected E→E.Nonempty→E⊆V→K⊆Periodic→
    V\K⊆Y→V\E⊆Z→(∀z∈E,f z=y→z∈M)→
    (η 0∈K∨η 0∉E)→η 0∉M→(∀t∈Ioc 0 1,f (η t)∉bush P)→
    ExteriorPair E ψ ξ →
    ∃W:Set ℂ,∃η':ℝ→ℂ,∃G:Fin (d-1)→Set ℂ,∃tip:Fin (d-1)→ℂ,
      IsOpen W∧IsSimplyConnected W∧IsBounded W∧E⊆W∧W\K⊆Y∧W\E⊆Z∧
      Continuous η'∧η' 0∈K∧(∀t∈Ioc 0 1,η' t∉E)∧
      Nonempty (CertifiedRelativeFan hd c K E M W G tip η' (ψ:=ψ) Ref)∧
      (∀i,tip i≠a)∧(W\K)\(η' '' Icc 0 1)⊆D∧
      ActualIslandContactGeometry hd c E M W D Periodic η' (φ:=ψ) Ref:=by
  intro f Q P a K E D hEc hEconn hEn hEV hKC hVY hVZ hM hηCase hηNot hηOut hExt
  obtain ⟨ha0,hFa,hA,hY,hQ,hMap,hReg,hCrit,hTouch,hFan,hDis,hFull⟩:=
    actual_relative_critical_flower_inverse_fans hd hq hc hy Lold L O R hSub hyK hGap₀.1 hPer hMin
  have hKsub:K⊆E:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i,(hMap i).1 hi⟩
  have hTip(ζ:ℂ)(hζ:ζ^d=1)(hne:ζ≠1):ζ*a≠a:=by
    intro he
    exact hne (mul_right_cancel₀ ha0 (by simpa using he))
  have hChoose:∃(V':Set ℂ) (η':ℝ→ℂ),IsOpen V'∧IsBounded V'∧E⊆V'∧V'⊆V∧Continuous η'∧η' 0∈K∧
      (∀ζ:ℂ,ζ^d=1→ζ≠1→η' 0≠ζ*a)∧
      (∀t∈Ioc 0 1,f (η' t)∉bush P)∧
      (V'\K)\(η' '' Icc 0 1)⊆D:=by
    rcases hηCase with hOwn|hForeign
    · refine ⟨V,η,hV,hVb,hEV,subset_rfl,hη,hOwn,?_,hηOut,?_⟩
      · intro ζ hζ hne he
        have htip:ζ*a∈K:=
          mem_iUnion.2 ⟨⟨0,by omega⟩,(hFan ζ hζ hne).2.1⟩
        have hm:f (ζ*a)=y:=(rotation_maps hζ).trans hFa
        exact hηNot (he.symm ▸ hM _ (hKsub htip) hm)
      · intro z hz
        exact ⟨hVY hz.1,hz.2⟩
    · let V':=V\(η '' Icc 0 1)
      have hTrace:IsCompact (η '' Icc (0:ℝ) 1):=isCompact_Icc.image hη
      have hETr:Disjoint E (η '' Icc 0 1):=by
        rw[disjoint_left]
        rintro z hz ⟨t,ht,rfl⟩
        rcases ht.1.eq_or_lt with he|he
        · exact hForeign (he.symm ▸ hz)
        · exact hηOut t ⟨he,ht.2⟩ hz
      obtain ⟨η',hη',hη'0,hη'K,hη'Tip,hη'out⟩:=
        actual_periodic_bush_dummy_marked_access hd hq hc hy Lold L O R hSub hyK hGap₀.1 hPer hMin
      refine ⟨V',η',hV.sdiff hTrace.isClosed,hVb.subset sdiff_subset,
        fun z hz=>⟨hEV hz,fun he=>disjoint_left.1 hETr hz he⟩,sdiff_subset,hη',hη'K,hη'Tip,hη'out,?_⟩
      intro z hz
      exact ⟨hVY ⟨hz.1.1.1,hz.1.2⟩,hz.1.1.2⟩
  obtain ⟨V',η',hVo,hVb',hEV',hV'V,hη',hη0,hηTip,hηOut',hVD⟩:=hChoose
  obtain ⟨W,hWo,hWs,hWb,hEW,hWV⟩:=actual_small_simply_connected_neighborhood hExt hEc hEconn hEn hVo hVb' hEV'
  obtain ⟨e,⟨Cert⟩⟩:=actual_relative_fan_geometry_certified_of_tip_avoid hd hq hc hy Lold L O R hSub hyK
    hGap₀ hB1 hPer hMin hcS hWo hη' Ref hEW hM hη0 hηTip hηOut' hExt
  have hDW:(W\K)\(η' '' Icc 0 1)⊆D:=fun z hz=>hVD ⟨⟨hWV hz.1.1,hz.1.2⟩,hz.2⟩
  refine ⟨W,η',_,_,hWo,hWs,hWb,hEW,fun z hz=>hVY ⟨hV'V (hWV hz.1),hz.2⟩,
     fun z hz=>hVZ ⟨hV'V (hWV hz.1),hz.2⟩,hη',hη0,hηOut',⟨Cert⟩,?_,hDW,?_⟩
  · intro i
    exact hTip (e i).val (e i).2.1 (e i).2.2
  · exact Or.inr ⟨K,_,_,⟨Cert.geom⟩,hDW,hKC⟩

end GeneralMultibrot.ActualALCriticalHostAvoidance
