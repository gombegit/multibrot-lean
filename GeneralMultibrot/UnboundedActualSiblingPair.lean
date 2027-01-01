/- Exact true sibling characteristic parameter pair for a selected
physical bin. The old characteristic slit excludes noncritical-value
phase shifts; the actual child-center characteristic minimum picks
the two nearest literal words. -/
module
public import GeneralMultibrot.UnboundedActualSiblingSlitShift
public import GeneralMultibrot.UnboundedActualSiblingWakeAngles
public import GeneralMultibrot.UnboundedActualSiblingWordOrbit
public import GeneralMultibrot.UnboundedActualSiblingGapCompare
public import GeneralMultibrot.UnboundedActualSatelliteMinWake
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingPair
open UnboundedActualSiblingSlitShift UnboundedActualSiblingWakeAngles UnboundedActualSiblingWordOrbit
open UnboundedActualSiblingGapCompare UnboundedActualNamedNeutralOrbit UnboundedSiblingShortestPair
open UnboundedActualSlowPortraitRays UnboundedSiblingAnglesGeneral UnboundedActualSatelliteMinWake
open ActualDynamicalBoettcher ActualParameterBoettcher ParameterRaysCore ExteriorCovering
open ActualDynamicalRayOrder ActualRayReturnOrder ActualCoLandingPeriod ActualPeriodicParameterLanding
open ActualRayStripPullback ActualDynamicalSectorSeparation ActualParameterShiftedModel ActualParameterSectorSeparation
open ActualParameterRaySectors CenterPhaseDynamics CenterContactDynamics UnboundedActualCenterWind
open ParabolicParameterPhaseExact UnramifiedRaySwitch ActualRepellingColandingLocus PeriodicParameterExclusion
set_option maxHeartbeats 3200000

theorem actual_sibling_pair_from_bin {d p q n:ℕ}(hd:2≤d)(hp:2≤p)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c₀ r₀ r b c:ℂ}(hc₀:IsCenter d c₀ p) (hc:IsCenter d c (p*q))
    (hr₀:r₀∈parabolicReturnParameters d n)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c₀))(hrne:r≠r₀)
    (hrChild:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q)
    (G:MarkedPhaseFamily d p c₀)
    {α β:ℝ}(hAB:α<β)(hB1:β<α+1)(hHalf:β-α≤1/2)
    (hPA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r₀))
    (hPB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r₀))
    (hWake:c₀∈connectedComponentIn (actualClosedParameterRay E α r₀∪actualClosedParameterRay E β r₀)ᶜ
      (parameterStrip E (1,(α+β)/2)))
    (hDA:Tendsto (fun t=>physicalStrip hd c₀ (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hDB:Tendsto (fun t=>physicalStrip hd c₀ (t,β)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hAP:(phaseAngle α)^(d^p)=phaseAngle α)
    (hMark:G.H 1 1∈phaseContacts d c₀ p 1)(hμ:cycleMultiplier d c₀ (G.H 1 1) p≠0)
    (hOnly:∀z∈centerMarks d c₀,z∈connectedComponentIn
      (actualClosedRay hd c₀ α (G.H 1 1)∪actualClosedRay hd c₀ β (G.H 1 1))ᶜ
      (physicalStrip hd c₀ (1,(α+β)/2))→z=c₀)
    {A B:ℤ}(hDigit:A<B)
    (hWords:∀j∈Icc (1:ℕ) q,gam d p A B q j∈Ioo α β)
    {z:ℂ}(hz:z∈closure (phaseFatou d c₀ 1))(hγ:gam d p A B q q∈landingAngles d hd c₀ z)
    (hRoot:∃ w,PeriodicPointOfPeriod d r w (p*q)∧‖cycleMultiplier d r w (p*q)‖=1∧
      Tendsto (DynamicalRays.rayPt (fun t=>globalChi d hd t.1 t.2) r (phaseAngle (gam d p A B q q))) (𝓝[>]0) (𝓝 w)):
    let a:=gam d p A B q q
    let b':=gam d p A B q (q-1)
    Tendsto (ParameterRaysCore.rayPt E (phaseAngle a)) (𝓝[>]0) (𝓝 r)∧
    Tendsto (ParameterRaysCore.rayPt E (phaseAngle b')) (𝓝[>]0) (𝓝 r)∧
    c∈connectedComponentIn (actualClosedParameterRay E a r∪actualClosedParameterRay E b' r)ᶜ
      (parameterStrip E (1,(a+b')/2)):=by
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  have hN:0<p*q:=Nat.mul_pos hp0 hq0
  obtain ⟨U,V,hUV,hV1,hUP,hVP,hUL,hVL,hCW,y,hy,hUY,hVY,hMin⟩:=
    actual_satellite_center_characteristic_min_wake hd hq E hE hc hrChild hb hPrim
  let γ:=gam d p A B q q
  let δ:=gam d p A B q (q-1)-γ
  have hgI:=hWords q ⟨by omega,le_rfl⟩
  have hgI':=hWords (q-1) ⟨by omega,by omega⟩
  have hδ:δ<1/2:=by dsimp [δ,γ];linarith [hgI.1,hgI'.2]
  have hVgap:V-U≤δ:=actual_sibling_gap_compare hd hq E hE hb hPrim hc.mem_multibrotSet hy hUP hUL hUY hMin hDigit (by dsimp [γ] at *;linarith [hgI.1,hgI'.2]) hRoot
  have hrM:r∈multibrotSet d:=ray_landing_mem hd E (norm_phaseAngle U) hUL
  have hNamed:=actual_neutral_rays_named_orbit hd hq E hE hb hPrim hUP hUL
  obtain ⟨a₀,i₀,hγU⟩:=hNamed (phaseAngle γ) (norm_phaseAngle γ) hRoot
  have hVcl:r∈closure (phaseParameters d (fun t=>globalPhi d hd t.1 t.2) (phaseAngle V)):=by
    apply mem_closure_of_tendsto hVL
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE (norm_phaseAngle V) ht
  obtain ⟨a₁,i₁,hVU⟩:=hNamed (phaseAngle V) (norm_phaseAngle V)
    (periodic_phase_cluster_has_indifferent_landing hd hrM (norm_phaseAngle V) hN hVP hVcl)
  have hUγ:phaseAngle U=(phaseAngle γ)^(d^(p*q-a₀)):=by
    rw [hγU,←pow_mul,←pow_add,show a₀+(p*q-a₀)=p*q by omega,hUP]
  have hVγ:phaseAngle V=(phaseAngle γ)^(d^(p*q-a₀+a₁)):=by
    rw [hVU,hUγ,←pow_mul,←pow_add]
  obtain ⟨u,hu,huU⟩:=actual_boundary_parameter_angle_in_wake hd E (hc₀.hasAttractingCycle hd) hr₀ hr hrne hAB hB1 hPA hPB hWake hUL
  obtain ⟨v,hv,hvV⟩:=actual_boundary_parameter_angle_in_wake hd E (hc₀.hasAttractingCycle hd) hr₀ hr hrne hAB hB1 hPA hPB hWake hVL
  have hL (x:ℝ)(hxL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle x)) (𝓝[>]0) (𝓝 r))
      (hxP:(phaseAngle x)^(d^(p*q))=phaseAngle x):
      ∀ j:ℕ,0<j→(phaseAngle x)^(d^j)=phaseAngle x→p*q≤j:=by
    intro j hj he
    exact Nat.le_of_dvd hj ((parabolic_parameter_landed_phase_exact_period hd hq0 E hE hb hPrim
      ⟨norm_phaseAngle x,⟨p*q,hN,hxP⟩,hxL⟩).2 j hj he)
  have huP:(phaseAngle u)^(d^(p*q))=phaseAngle u:=by rwa [huU]
  have hvP:(phaseAngle v)^(d^(p*q))=phaseAngle v:=by rwa [hvV]
  have huL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle u)) (𝓝[>]0) (𝓝 r):=by rwa [huU]
  have hvL:Tendsto (ParameterRaysCore.rayPt E (phaseAngle v)) (𝓝[>]0) (𝓝 r):=by rwa [hvV]
  have huShift:phaseAngle u=(phaseAngle γ)^(d^(p*q-a₀)):=huU.trans hUγ
  have hvShift:phaseAngle v=(phaseAngle γ)^(d^(p*q-a₀+a₁)):=hvV.trans hVγ
  have huDiv:=actual_shift_in_parent_slit hd hp hq hc₀ G hAB hB1 hDA hDB hAP hMark hμ hOnly hγ hz hu huP (hL u huL huP) huShift
  have hvDiv:=actual_shift_in_parent_slit hd hp hq hc₀ G hAB hB1 hDA hDB hAP hMark hμ hOnly hγ hz hv hvP (hL v hvL hvP) hvShift
  obtain ⟨j,hj,hUeq⟩:=shifted_base_literal_in_slit hd hp0 hq A B hB1 hu hWords huDiv huShift
  obtain ⟨l,hl,hVeq⟩:=shifted_base_literal_in_slit hd hp0 hq A B hB1 hv hWords hvDiv hvShift
  obtain ⟨hOrd,hGap,m,hmU,hmV⟩:=normalized_pair_same_turn hHalf hu hv huU hvV (sub_pos.2 hUV) hVgap hδ
  have hOrd':gam d p A B q j<gam d p A B q l:=by rwa [←hUeq,←hVeq]
  have hMin':gam d p A B q l-gam d p A B q j≤gam d p A B q (q-1)-gam d p A B q q:=by
    rw [←hUeq,←hVeq,←hGap]
    exact hVgap
  obtain ⟨hj',hl'⟩:=shortest_literal_pair hd hp0 hq hDigit hj hl hOrd' hMin'
  rw [hj'] at hUeq
  rw [hl'] at hVeq
  refine ⟨hUeq ▸ huL,hVeq ▸ hvL,?_⟩
  have hcut (x:ℝ):actualClosedParameterRay E (x+m) r=actualClosedParameterRay E x r:=by
    unfold actualClosedParameterRay
    congr 1
    funext s
    unfold completedParameterRay extendLanding
    split_ifs with hs
    · exact parameterStrip_turn E s x m
    · rfl
  rw [←hUeq,←hVeq]
  rw [hmU,hmV,hcut,hcut,show (u+m+(v+m))/2=(u+v)/2+(m:ℝ) by ring,parameterStrip_turn] at hCW
  exact hCW

end GeneralMultibrot.UnboundedActualSiblingPair
