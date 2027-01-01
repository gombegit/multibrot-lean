/- Physical absolute nonreturn after an arbitrary finite renormalization
prefix. All true marked dividing rays, actual parameter puzzle motion,
dynamical strict rings and their high-sample diagonal counts are used
on the original parameter plane, without assuming tuning homeomorphism. -/
module
public import GeneralMultibrot.ActualMultiStarInteriorExhaustion
public import GeneralMultibrot.ActualMultiNonreturnRepellingTransfer
public import GeneralMultibrot.ActualMultiParameterFiberInfiniteOrbit
public import GeneralMultibrot.ActualMultiNonreturnParameterRingRigidity
public import GeneralMultibrot.ActualDividingBaseRootOff
public import GeneralMultibrot.CanonicalActualSmallSameSideComplete
public import GeneralMultibrot.ActualCharacteristicCenterRealization
public import GeneralMultibrot.ActualFinitePrefixDividingNonreturn
public import GeneralMultibrot.FinalTopology
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterPuzzleGeometry
open GeneralMultibrot.ActualMultiStarInteriorExhaustion GeneralMultibrot.ActualMultiNonreturnRepellingTransfer
open GeneralMultibrot.ActualMultiParameterFiberInfiniteOrbit GeneralMultibrot.ActualMultiNonreturnParameterRingRigidity
open GeneralMultibrot.ActualDividingBaseRootOff GeneralMultibrot.ActualDividingPeriodicPhases
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarTrimmedGraph
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PeriodicParameterLanding
open GeneralMultibrot.ParabolicParameterPhaseExact GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualFinitePrefixDividingNonreturn GeneralMultibrot.ActualMarkedMixedDividingCensus
open GeneralMultibrot.ActualGlobalMixedCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus
namespace GeneralMultibrot.ActualFinitePrefixParameterRigidity
set_option maxHeartbeats 3500000

theorem actual_multistar_nonreturn_parameter_nest_singleton {d Q N:ℕ}(hd:2 ≤ d)(hQ:0 < Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}(ha:a∈RepellingInfinite d)
    {R:ℝ}(hR:0 < R)(hNo:∀i:ℕ,0 < i→criticalOrbit d a i∉multiPiece hd a Q R N 0):
    (⋂n:ℕ,closure (parameterPiece E (dividingPhases d hd a Q) (R/(d:ℝ)) a n))={a}:=by
  let A:=dividingPhases d hd a Q
  let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
  let K:=⋂n:ℕ,closure (U n)
  let B:=paramLanding E '' A
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hR':0 < R/(d:ℝ):=by positivity
  have hA:A⊆eventualPhaseSet d 0 Q:=fun _ hu=>hu.1
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=dividing_forward hd hQ ha
  have hSelf:Indistinguishable d a a:=fun L _ _ haL _=>mem_connectedComponentIn haL
  obtain ⟨hK,hKc,hKM,haK,_⟩:=actual_parameter_nest_continuum hd hQ E hE hA hF hR' ha ha hSelf
  have hInterior(c:ℂ)(hc:c∈K∩U 0):∀n:ℕ,c∈U n:=
    actual_multistar_parameter_interior_exhaustion hd hQ E hE ha hR hNo c (hKM hc.1) hc.2 (mem_iInter.1 hc.1)
  have hRep(c:ℂ)(hc:c∈K∩U 0):c∈RepellingInfinite d:=by
    have hAll:=hInterior c hc
    exact ⟨hKM hc.1,actual_multi_nonreturn_parameter_cycles_repelling hd hQ E hE ha hR hNo (hKM hc.1) hAll,
      actual_multi_parameter_fiber_critical_orbit_injective hd hQ E hE ha hR hNo hAll⟩
  have hGeom:=actual_parameterPiece_geometry hd hQ E hE hA hR' ha 0
  have hPull:pulledPhases d 0 A=A:=by
    ext u
    simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
    exact ⟨And.right,fun hu=>⟨(hA hu).1,hu⟩⟩
  have hRays(u:ℂ)(hu:u∈A):Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 (paramLanding E u)):=by
    obtain ⟨c,_,_,hL⟩:=actual_periodic_parameter_ray_lands hd E hE (hA hu).1 hQ (by simpa using (hA hu).2)
    exact paramLanding_spec hL
  have hEndpoints:K\U 0⊆B:=by
    intro c hc
    have hFront:c∈frontier (U 0):=by
      rw [hGeom.2.1.frontier_eq]
      exact ⟨mem_iInter.1 hc.1 0,hc.2⟩
    have hRegion:IsOpen (parameterPuzzleRegion E A (R/(d:ℝ))):=
      (parameterPuzzleRegion_properties hd hQ E hE hA hR').1
    change c∈frontier (connectedComponentIn (parameterPuzzleRegion E (pulledPhases d 0 A) ((R/(d:ℝ))/(d:ℝ)^0)) a) at hFront
    rw [hPull,pow_zero,div_one] at hFront
    have hOff:=TauCeti.frontier_connectedComponentIn_subset_compl hRegion a hFront
    have hCut:c∈paramCuts E A:=by
      by_contra h
      exact hOff ⟨by change greenPotential d c 0 < R/(d:ℝ);rw [greenPotential_zero_of_mem hd (hKM hc.1)];exact hR',h⟩
    obtain ⟨u,hu,hC⟩:=mem_iUnion₂.1 hCut
    have hI:c∈multibrotSet d∩ParameterRaysCore.closedRay E u (paramLanding E u):=⟨hKM hc.1,hC⟩
    rw [ParameterRaysCore.closedRay_inter_multibrot hd E (hA hu).1 (hRays u hu),mem_singleton_iff] at hI
    exact ⟨u,hu,hI.symm⟩
  have hBf:B.Finite:=(dividing_finite hd hQ a).image _
  obtain ⟨ρ,hρ,hSep⟩:=actual_finite_mark_separation hBf
  obtain ⟨Y⟩:=actual_multistar_labels hd hQ E hE ha hA hF hR
  have hKU:K⊆U 0:=by
    intro r hrK
    by_contra hrOut
    have hrB:r∈B:=hEndpoints ⟨hrK,hrOut⟩
    have hrB':=hrB
    obtain ⟨u,hu,he⟩:=hrB'
    have hRay:Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>]0) (𝓝 r):=he ▸ hRays u hu
    have hUPar:PeriodicLanded E r u:=⟨(hA hu).1,⟨Q,hQ,by simpa using (hA hu).2⟩,hRay⟩
    obtain ⟨r',hr'M,⟨b,hb,hμ⟩,hr'L⟩:=actual_periodic_parameter_ray_lands hd E hE (hA hu).1 hQ (by simpa using (hA hu).2)
    have hrEq:r'=r:=tendsto_nhds_unique hr'L hRay
    subst r'
    let p:=minimalPeriod (criticalIter d r) b
    have hp:ExactPeriodicPoint d r b p:=periodicPoint_minimalPeriod hb
    obtain ⟨k,hk⟩:p∣Q:=(show IsPeriodicPt (criticalIter d r) Q b from hb.2).minimalPeriod_dvd
    have hk0:0 < k:=by
      by_contra! h
      have he:k=0:=by omega
      rw [hk,he,mul_zero] at hQ
      omega
    have hPow:(cycleMultiplier d r b p)^k=1:=by rw [hk,cycleMultiplier_multiple hp.periodic] at hμ;exact hμ
    let q:=orderOf (cycleMultiplier d r b p)
    have hq:0 < q:=(isOfFinOrder_iff_pow_eq_one.2 ⟨k,hk0,hPow⟩).orderOf_pos
    have hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q:=IsPrimitiveRoot.orderOf _
    have huP: u^(d^(p*q))=u:=(parabolic_parameter_landed_phase_exact_period hd hq E hE hp hPrim hUPar).1
    have huData:=hu
    obtain ⟨_,x,hux,hTwo⟩:=huData
    have hFull:= (dividing_is_full hd hQ ha (show u∈A from hu) hux).1
    obtain ⟨v,hv,hvNe⟩:∃v∈actualLandedPhases d hd a x,u≠v:=by
      obtain ⟨v,hv,w,hw,hvw⟩:=hTwo
      by_cases he:u=v
      · exact ⟨w,hw,he.symm ▸ hvw⟩
      · exact ⟨v,hv,he⟩
    have hvA:v∈A:=hFull hv
    have hxP:=dividing_periodic_mark hd hQ ha.1 (hA hu) hux
    let s:=minimalPeriod (criticalIter d a) x
    have hs:ExactPeriodicPoint d a x s:=periodicPoint_minimalPeriod hxP
    have hsμ:cycleMultiplier d a x s≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hs.periodic)).ne')
    have hvP:v^(d^(p*q))=v:=periodic_anchor_forces_every_landing_phase hd ha.1 hs hsμ (Nat.mul_pos hp.1 hq) hux.1 hv.1 hux.2 hv.2 huP
    have hYeqA:Y.Y u a=x:=by
      have he':actualPeriodicRay d χ a u Q=DynamicalRays.rayPt χ a u:=funext (base_periodic_ray_eq hd ha.1 u)
      have h:=Y.land u hu a hGeom.1
      change Tendsto (actualPeriodicRay d χ a u Q) (𝓝[>]0) (𝓝 (Y.Y u a)) at h
      rw [he'] at h
      exact tendsto_nhds_unique h hux.2
    have hYeqB:Y.Y v a=x:=by
      have he':actualPeriodicRay d χ a v Q=DynamicalRays.rayPt χ a v:=funext (base_periodic_ray_eq hd ha.1 v)
      have h:=Y.land v hvA a hGeom.1
      change Tendsto (actualPeriodicRay d χ a v Q) (𝓝[>]0) (𝓝 (Y.Y v a)) at h
      rw [he'] at h
      exact tendsto_nhds_unique h hv.2
    have hYcol:=Y.agree u hu v hvA a hGeom.1 (hYeqA.trans hYeqB.symm)
    have hCol:∀c∈U 0∩multibrotSet d,∃y:ℂ,
      Tendsto (DynamicalRays.rayPt χ c u) (𝓝[>]0) (𝓝 y)∧
      Tendsto (DynamicalRays.rayPt χ c v) (𝓝[>]0) (𝓝 y):=by
      intro c hc
      have hLa:=Y.land u hu c hc.1
      have hLb:=Y.land v hvA c hc.1
      change Tendsto (actualPeriodicRay d χ c u Q) (𝓝[>]0) (𝓝 (Y.Y u c)) at hLa
      change Tendsto (actualPeriodicRay d χ c v Q) (𝓝[>]0) (𝓝 (Y.Y v c)) at hLb
      rw [show actualPeriodicRay d χ c u Q=DynamicalRays.rayPt χ c u from funext (base_periodic_ray_eq hd hc.2 u)] at hLa
      rw [show actualPeriodicRay d χ c v Q=DynamicalRays.rayPt χ c v from funext (base_periodic_ray_eq hd hc.2 v),←hYcol hc.1] at hLb
      exact ⟨Y.Y u c,hLa,hLb⟩
    have hLocal:K\{r}∩ball r ρ⊆U 0:=by
      intro c hc
      by_contra hOut
      have hcB:=hEndpoints ⟨hc.1.1,hOut⟩
      have hcNe:c≠r:=fun he=>hc.1.2 (mem_singleton_iff.2 he)
      exact not_le_of_gt (mem_ball.1 hc.2) (hSep c hcB r hrB hcNe)
    obtain ⟨α,hα⟩:=exists_real_angle hux.1
    have hAP:(phaseAngle α)^(d^(p*q))=phaseAngle α:=by rwa [hα]
    have hAL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r):=by rwa [hα]
    have hAv:phaseAngle α≠v:=by rwa [hα]
    exact actual_dividing_root_off hd hq E hE hGeom.2.1 hGeom.2.2.1 hrOut (hKM hrK) hp hPrim
      hAP hAL hv.1 hvP hAv (by simpa only [hα] using hCol) hK hKc.isPreconnected hKM
      ⟨haK,hGeom.1⟩ hRep hρ hLocal hrK
  have hKAll:∀n:ℕ,K⊆U n:=fun n c hc=>hInterior c ⟨hc,hKU hc⟩ n
  have hss:=actual_multi_nonreturn_exhausted_parameter_nest_subsingleton hd hQ E hE ha hR hNo hKc.isPreconnected hKAll
  apply subset_antisymm
  · intro c hc
    exact mem_singleton_iff.2 (hss hc haK)
  · intro c hc
    exact (mem_singleton_iff.1 hc).symm ▸ haK

theorem actual_multistar_nonreturn_pair_eq {d Q N:ℕ}(hd:2 ≤ d)(hQ:0 < Q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c){a b:ℂ}(ha:a∈RepellingInfinite d)
    (hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {R:ℝ}(hR:0 < R)(hNo:∀i:ℕ,0 < i→criticalOrbit d a i∉multiPiece hd a Q R N 0):a=b:=by
  have hA:dividingPhases d hd a Q⊆eventualPhaseSet d 0 Q:=fun _ hu=>hu.1
  obtain ⟨_,_,_,_,hbK⟩:=actual_parameter_nest_continuum hd hQ E hE hA (dividing_forward hd hQ ha)
    (by positivity:0 < R/(d:ℝ)) ha hb hCut
  have hEq:=actual_multistar_nonreturn_parameter_nest_singleton hd hQ E hE ha hR hNo
  exact (mem_singleton_iff.1 (hEq ▸ hbK)).symm

/-- The actual strengthened generator terminates in a nonreturning
relative principal nest after any finite satellite/primitive prefix.
The original parameter pair is equal, not just its model images. -/
theorem actual_finite_prefix_terminal_nonreturn_pair_eq {d:ℕ}(hd:2 ≤ d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (V:ℕ→MixedState d hd a b)(hV:(V 0).1=1)(m:ℕ)
    (hSteps:∀i < m,DividingMixedNext (V i) (V (i+1)))
    {C:SharedRelativeCharts (V m).2}{R R':ℝ}(T:PrincipalState C R R')(hR:0 < R)(hNo:NoReturnAt T):a=b:=by
  obtain ⟨D,Q,hQ,hAway⟩:=actual_finite_prefix_dividing_nonreturn hd ha hb hCut V hV m hSteps T hR hNo
  have hPow:0<(d:ℝ)^D:=by positivity
  apply actual_multistar_nonreturn_pair_eq hd hQ E hE ha hb hCut hPow (N:=D)
  intro i hi
  unfold multiPiece multiRegion
  rw [div_self hPow.ne']
  exact hAway i hi

end GeneralMultibrot.ActualFinitePrefixParameterRigidity
