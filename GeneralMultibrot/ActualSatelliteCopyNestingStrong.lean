/-
Actual satellite narrow-copy nesting for two consecutive physical
stages with a genuine common source and a connected younger copy.
All root limits, strict wake nesting, physical selected returns and
marked anchor memberships are derived from the actual parameter rays.
Only connectivity of the younger parameter survivor copy remains an
explicit hypothesis; no tuning or MLC postulate.
-/
module
public import GeneralMultibrot.ActualSatelliteCopyNesting

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualNestedCharacteristicAnchors
open GeneralMultibrot.ActualConnectedNarrowAnchor GeneralMultibrot.ActualNarrowChildAnchor
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ParabolicParameterPhaseExact GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualSatelliteCopyNesting GeneralMultibrot.ActualCanonicalDividerRootLimit
open GeneralMultibrot.ActualWakeFullMarkBranch
namespace GeneralMultibrot.ActualSatelliteCopyNestingStrong
set_option maxHeartbeats 3000000
theorem stage_canonical_with_multiplier {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}(S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ Y:ℂ→ℂ,AnalyticOnNhd ℂ Y S.wake∧
      (∀c∈S.wake,ExactPeriodicPoint d c (Y c) p∧1<‖cycleMultiplier d c (Y c) (p*q)‖∧
        Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle S.A) (p*q))
          (𝓝[>] 0) (𝓝 (Y c)))∧
      ∃ z:ℂ,ExactPeriodicPoint d S.r z p∧cycleMultiplier d S.r z p=cycleMultiplier d S.r S.rootPoint p∧
        Tendsto Y (𝓝[S.wake] S.r) (𝓝 z):=by
  have hAL:Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) a (phaseAngle S.A) (p*q))
      (𝓝[>] 0) (𝓝 S.x):=by
    have h:=S.aLeft
    change Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) a (phaseAngle S.A)) (𝓝[>] 0) (𝓝 S.x) at h
    exact h.congr' (Eventually.of_forall fun t=>by rw [actualPeriodicRay,dite_eq_left S.aM])
  obtain ⟨Y,hYa,_,hY⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle S.A) S.pos S.AP
    S.wake_open S.wake_preconnected S.wakeColand S.aWake S.xExact hAL
  obtain ⟨z,hz,hMu,hYL,_⟩:=actual_canonical_divider_root_limit hd S.q_ge E hE S.centerExact S.rootInCenterClosure
    S.rootExact S.rootPrimitive S.AB S.short S.leftRay S.rightRay S.AP
      (hYa.continuousOn.mono sdiff_subset) (fun c hc=>⟨S.pos,(show IsPeriodicPt (criticalIter d c) p (Y c)
        from (hY c hc.1).1.periodic.2).mul_const q⟩) (fun c hc=>(hY c hc.1).2.2)
  exact ⟨Y,hYa,hY,z,hz,hMu,hYL⟩

theorem actual_consecutive_satellite_copies_nested_strong {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hConn:IsConnected C.copy):
    C.copy⊆P.copy ∧ C.copy⊆P.wake ∧
      ∃ X:ℂ→ℂ,ContinuousOn X C.copy ∧
        cycleMultiplier d C.r (X C.r) (p*q)=cycleMultiplier d C.r C.rootPoint (p*q) ∧
        ∀ c∈C.copy,ExactPeriodicPoint d c (X c) (p*q)∧
          X c∈narrowPuzzle hd c (p*q) P.A P.B ∧
          (c≠C.r→C.A∈landingAngles d hd c (X c)∧C.B∈landingAngles d hd c (X c)):=by
  let n:=p*q
  let m:=n*s
  have hn:0<n:=P.pos
  have hp:0<p:=P.xExact.1
  have hpn:p<n:=by dsimp [n];nlinarith [P.q_ge]
  have hnm:n<m:=by dsimp [m];nlinarith [C.q_ge]
  obtain ⟨y,hy,hyRep,hyA,hyB,hcU,L,hLU,hLVc,hLVb,hLVf,hLSkip,hL0,hyK,hcK,hKC,hKK,hKEq,hKRet,hKLower⟩:=
    P.phase hE P.aInCopy P.a_ne_root
  obtain ⟨v,hv,hvRep,hvA,hvB,hcV,J,hJU,hJVc,hJVb,hJVf,hJSkip,hJ0,hvJ,hcJ,hJC,hJJ,hJEq,hJRet,hJLower⟩:=
    C.phase hE C.aInCopy C.a_ne_root
  have hyv:y≠v:=by
    intro he
    have hp':=hv.2
    rw [←he,hy.2] at hp'
    omega
  have hyJ:y∉criticalIter d a '' littleFill J:=by
    intro h
    exact hyv (hJLower y h p hp (hpn.trans hnm) hy.periodic.2)
  obtain ⟨⟨k,hkA,hkB⟩,hvK⟩:=actual_nested_characteristic_inner_anchor hd P.aM P.AB P.short C.AB C.short
    hyA hyB hvA hvB hcU hcV hKC hJC hKK hJJ hcK hyK hcJ hvJ hyJ
  have hvW:v∈narrowPuzzle hd a n P.A P.B:=by
    have hvClose:v∈closure (narrowPuzzle hd a n P.A P.B):=by
      change v∈criticalIter d a '' littleFill L at hvK
      rw [hKEq] at hvK
      simpa using hvK 0
    exact actual_narrow_fixed_anchor_closure_interior hd P.aM P.AB P.B1 hyA hyB P.AP
      hv.periodic.2 (periodic_point_filled hd hv.periodic) hyv.symm hvClose
  have hrU:P.r≠C.r:=by
    intro he
    have hR:PeriodicLanded E P.r (phaseAngle C.A):=he.symm ▸ C.leftRay
    have hh:=(parabolic_parameter_landed_phase_exact_period hd (by have:=P.q_ge;omega) E hE
      P.rootExact P.rootPrimitive hR).1
    exact (not_le_of_gt hnm) (C.AM n hn hh)
  have hShift:C.wake=Wake E (C.A+k) (C.B+k) C.r (parameterStrip E (1,((C.A+k)+(C.B+k))/2)):=by
    unfold Stage.wake Wake Cut
    rw [closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
      closedParameterRay_eq_phase hd E,closedParameterRay_eq_phase hd E,
      phaseAngle_add_int,phaseAngle_add_int,
      show ((C.A+(k:ℝ))+(C.B+(k:ℝ)))/2=(C.A+C.B)/2+k by ring,parameterStrip_turn]
  have hNest:C.copy⊆P.wake:=by
    have hCL:PeriodicLanded E C.r (phaseAngle (C.A+k)):=by simpa only [phaseAngle_add_int] using C.leftRay
    have hCR:PeriodicLanded E C.r (phaseAngle (C.B+k)):=by simpa only [phaseAngle_add_int] using C.rightRay
    have he:=actual_strict_parameter_wake_inner_all hd E hkA (show C.A+(k:ℝ)<C.B+k by linarith [C.AB])
      hkB P.B1 hrU P.leftRay P.rightRay hCL hCR
    have hSub:=C.copy_in_wake_or_root
    rw [hShift] at hSub
    exact hSub.trans he
  let N:=C.copy
  have hM:N⊆multibrotSet d:=fun _ h=>h.1
  have hOld(c:N):∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      P.A∈landingAngles d hd c y∧P.B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a P.x j)=landingAngles d hd c (orbitPoint d c y j))∧
      (c:ℂ)∈gapSector hd c y P.A P.B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo P.A P.B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y P.A P.B)):=
    P.mark hE (hM c.2) (hNest c.2)
  choose Y hY using hOld
  have hYn(c:N):PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖:=by
    refine ⟨⟨hn,(show IsPeriodicPt (criticalIter d c) p (Y c) from (hY c).1.periodic.2).mul_const q⟩,?_⟩
    rw [show n=p*q by rfl,cycleMultiplier_multiple (hY c).1.periodic,norm_pow]
    exact one_lt_pow₀ (hY c).2.1 (by have:=P.q_ge;omega:q≠0)
  obtain ⟨Z,hZa,hZ,root,hRoot,hRootMu,hRootLim⟩:=stage_canonical_with_multiplier C hE
  let X:ℂ→ℂ:=fun c=>if c=C.r then root else Z c
  have hWake(c:N)(hne:(c:ℂ)≠C.r):(c:ℂ)∈C.wake:=(C.copy_in_wake_or_root c.2).2.resolve_right
    (by simpa only [mem_singleton_iff] using hne)
  have hXexact(c:N):ExactPeriodicPoint d c (X c) n:=by
    by_cases he:(c:ℂ)=C.r
    · have hXr:X c=root:=by dsimp [X];rw [if_pos he]
      rw [hXr,he];exact hRoot
    · simpa only [X,if_neg he] using (hZ c (hWake c he)).1
  have hXCont:Continuous (fun c:N=>X c):=by
    apply continuous_iff_continuousAt.2
    intro c
    by_cases he:(c:ℂ)=C.r
    · rw [ContinuousAt,Metric.tendsto_nhds]
      intro ε hε
      have hnear:∀ᶠ z:ℂ in 𝓝 C.r,z∈C.wake→dist (Z z) root<ε:=
        eventually_nhdsWithin_iff.1 (hRootLim.eventually (ball_mem_nhds _ hε))
      have hcv:Tendsto (fun a:N=>(a:ℂ)) (𝓝 c) (𝓝 C.r):=by
        rw [←he];exact continuous_subtype_val.continuousAt.tendsto
      filter_upwards [hcv.eventually hnear] with z hz
      by_cases hz':(z:ℂ)=C.r
      · simp [X,he,hz',hε]
      · simpa only [X,if_neg hz',if_pos he] using hz (hWake z hz')
    · have hZ0:ContinuousAt Z (c:ℂ):=(hZa c (hWake c he)).continuousAt
      have hzC:ContinuousAt (fun c:N=>Z c) c:=hZ0.comp continuous_subtype_val.continuousAt
      apply hzC.congr
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds (show (c:ℂ)∈({C.r}:Set ℂ)ᶜ from he))] with z hz
      simp [X,show (z:ℂ)≠C.r from hz]
  have hXK(c:N):X c∈filledJuliaSet d c:=periodic_point_filled hd (hXexact c).periodic
  have hXY(c:N):X c≠Y c:=by
    intro he
    have e:=(hXexact c).2
    rw [he,(hY c).1.2] at e
    omega
  have hXLand(c:N)(he:(c:ℂ)≠C.r):C.A∈landingAngles d hd c (X c):=by
    have h:=(hZ c (hWake c he)).2.2
    change Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) c (phaseAngle C.A)) (𝓝[>] 0) (𝓝 (X c))
    have hray:actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle C.A) (n*s)=
        DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) c (phaseAngle C.A):=by
      funext t
      rw [actualPeriodicRay,dite_eq_left (hM c.2)]
    rw [hray] at h
    simpa only [X,if_neg he] using h
  have hSeed:∃ c₀:N,X c₀∈narrowPuzzle hd c₀ n P.A P.B:=by
    let a₀:N:=⟨a,C.aInCopy⟩
    have hx:X a₀=v:=tendsto_nhds_unique (hXLand a₀ C.a_ne_root) hvA
    exact ⟨a₀,by rw [hx];exact hvW⟩
  have hAnchor:∀ c:N, X c∈narrowPuzzle hd c n P.A P.B:=
    actual_connected_fixed_anchor_narrow hd hn hM hConn.isPreconnected P.AB P.B1 P.AP P.BP P.AM hYn
      (fun c=>(hY c).2.2.1) (fun c=>(hY c).2.2.2.1)
      (fun c=>(hY c).2.2.2.2.2.1)
      (fun c=>(hY c).2.2.2.2.2.2.1) (fun c=>(hY c).2.2.2.2.2.2.2)
      hXCont (fun c=>(hXexact c).periodic.2) hXK hXY hSeed
  have hInOff:∀c∈N,c≠C.r→c∈P.copy:=by
    intro c hc hne
    let c₀:N:=⟨c,hc⟩
    obtain ⟨w,hw,hwR,hwA,hwB,_,L',_,_,_,_,_,_,hwK,hcK',hKCon,hKGl,_,hKRet',hLower⟩:=
      C.phase hE hc hne
    have hx:X c=w:=tendsto_nhds_unique (hXLand c₀ hne) hwA
    have hyNot:Y c₀∉criticalIter d c '' littleFill L':=by
      intro h
      have he:=hLower (Y c₀) h p hp (hpn.trans hnm) (hY c₀).1.periodic.2
      exact hXY c₀ (hx.trans he.symm)
    have hAll:=actual_narrow_child_anchor_traps_all_old_returns hd (by have:=C.q_ge;omega:0<s) (hM hc)
      P.AB P.B1 (hY c₀).2.2.1 (hY c₀).2.2.2.1 P.AP (hYn c₀).1.2
      (hXexact c₀).periodic.2 hKCon hKGl hcK' (hx.symm ▸ hwK) hyNot (hAnchor c₀) hKRet'
    refine ⟨hM hc,Or.inr ⟨hNest hc,?_⟩⟩
    intro j
    have he:((criticalIter d c)^[n])^[j] c=criticalOrbit d c (n*j+1):=by
      change ((criticalIter d c)^[n])^[j] c=(criticalIter d c)^[n*j+1] 0
      rw [←iterate_mul,iterate_succ_apply,criticalIter_zero (by omega:d>0)]
    rw [←he]
    exact subset_closure (hAll j (mem_image_of_mem _ hcK'))
  obtain ⟨hPc,_⟩:=P.compact_root hE
  obtain ⟨_,hRootC⟩:=C.compact_root hE
  have hCroot:P.copy.Nonempty:=⟨a,P.aInCopy⟩
  have hRootIn:C.r∈P.copy:=closure_minimal (by intro c hc;exact hInOff c hc.1 hc.2) hPc.isClosed
    (connected_nontrivial_member_closure_other hConn.isPreconnected hRootC C.aInCopy C.a_ne_root)
  have hInc:N⊆P.copy:=fun c hc=>by
    by_cases h:c=C.r
    · exact h.symm ▸ hRootIn
    · exact hInOff c hc h
  refine ⟨hInc,hNest,X,continuousOn_iff_continuous_domRestrict.2 hXCont,?_,?_⟩
  · rw [show X C.r=root from by simp [X]]
    exact hRootMu
  · intro c hc
    let c₀:N:=⟨c,hc⟩
    refine ⟨hXexact c₀,hAnchor c₀,?_⟩
    intro hne
    obtain ⟨w,_,_,hwA,hwB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=C.phase hE hc hne
    have h:=tendsto_nhds_unique (hXLand c₀ hne) hwA
    exact ⟨hXLand c₀ hne,h.symm ▸ hwB⟩

end GeneralMultibrot.ActualSatelliteCopyNestingStrong
