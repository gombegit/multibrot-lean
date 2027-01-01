/- Actual all-degree Schleicher no-irrational-decoration reduction.
For any component X of the original compact limb minus its own
closed hyperbolic component, boundary bumping gives h. Local
finite low-cut complement near h contains genuine nearby X
sample x and a point y of original H. Connect x to original center
in the actual finite-cut chamber, identify its true same-parent
satellite limb, and use connectivity of X plus the exact real
child-ray cut to put the WHOLE component X in that same wake.
No assumed local connectivity of M, no tuning, no density. -/
module
public import GeneralMultibrot.ActualNoDecorationLocalChamber
public import GeneralMultibrot.ActualNoDecorationBoundaryBumping
public import GeneralMultibrot.ActualNoDecorationChamberSatellite
public import GeneralMultibrot.ActualNamedSatelliteWakeSeparation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationLocalChamber
open GeneralMultibrot.ActualNoDecorationBoundaryBumping GeneralMultibrot.ActualNoDecorationChamberSatellite
open GeneralMultibrot.ActualNoDecorationLowChamber GeneralMultibrot.ActualNoDecorationSameParent
open GeneralMultibrot.ActualNoDecorationCenterCut GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualNamedSatelliteWakeSeparation GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualFiniteCutPeriodicLamination
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualNoDecorationWholeWake
set_option maxHeartbeats 4500000

/-- Every point of the actual OPEN old wake outside the closed
period-p hyperbolic component lies in a literal closed satellite
limb attached to that very center. Moreover the entire child
closed limb lies in the old OPEN wake, with its original root
strictly excluded. -/
theorem actual_no_irrational_decorations_whole_wake
    {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a r b:ℂ}(ha:IsCenter d a p)
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hrPar:r∈parabolicReturnParameters d p)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r))
    (hB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r))
    (haW:a∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hbM:b∈multibrotSet d)(hbW:b∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hbOutside:b∉closure (connectedComponentIn (hyperbolicLocus d) a)):
    ∃q:ℕ,2≤q∧∃(s c z:ℂ)(C D:ℝ),C<D∧D<C+1∧
      Link d p q a c∧ExactPeriodicPoint d s z p∧IsPrimitiveRoot (cycleMultiplier d s z p) q∧
      s∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
      s∈closure (connectedComponentIn (hyperbolicLocus d) c)∧s≠r∧
      PeriodicLanded E s (phaseAngle C)∧PeriodicLanded E s (phaseAngle D)∧
      c∈Wake E C D s (parameterStrip E (1,(C+D)/2))∧
      b∈Wake E C D s (parameterStrip E (1,(C+D)/2))∧
      Limb E C D s (parameterStrip E (1,(C+D)/2))⊆Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
  let W:=Wake E A B r (parameterStrip E (1,(A+B)/2))
  let K:=Limb E A B r (parameterStrip E (1,(A+B)/2))
  let H:=connectedComponentIn (hyperbolicLocus d) a
  let S:=closure H
  let X:=connectedComponentIn (K\S) b
  have hp₀:0<p:=by omega
  have hLine:CutTopology.Line (multibrotSet d) (Cut E A B r) r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hA) (parameterStrip_lands_phase hd E hB)
  obtain ⟨hK,hKC,hKM,hrK⟩:=actual_closed_limb hd E hA hB (a:=parameterStrip E (1,(A+B)/2))
  have haH:a∈H:=mem_connectedComponentIn (ha.hasAttractingCycle hd)
  have haK:a∈K:=⟨attracting_mem_multibrotSet hd (ha.hasAttractingCycle hd),Or.inl haW⟩
  have hbK:b∈K:=⟨hbM,Or.inl hbW⟩
  have hbX:b∈X:=mem_connectedComponentIn ⟨hbK,hbOutside⟩
  have hX: X⊆K\S:=connectedComponentIn_subset _ _
  have hXW:X⊆W:=by
    intro x hx
    rcases (hX hx).1.2 with hw|hg
    · exact hw
    · have he:x=r:=mem_singleton_iff.1 (hLine.2 ▸ ⟨hKM (hX hx).1,hg⟩)
      exact ((hX hx).2 (he.symm ▸ hr)).elim
  obtain ⟨h,hh,hhX⟩:=actual_compact_continuum_boundary_bumping hK hKC.isPreconnected isClosed_closure
    ⟨a,haK,subset_closure haH⟩ (show b∈K\S from ⟨hbK,hbOutside⟩)
  obtain ⟨L⟩:=actual_low_atlas_exists hd hp₀ E hE
  obtain ⟨N,U,hNo,hhN,hU,hUsafe,hNU,hOnlyM⟩:=actual_center_local_safe_approach hd hp E hE L ha hr hh.2
    hrPar hAB hB1 hAP hBP hA hB haW
  obtain ⟨x,hxN,hxX⟩:=mem_closure_iff_nhds.1 hhX N (hNo.mem_nhds hhN)
  have hxM:x∈multibrotSet d:=hKM (hX hxX).1
  have hxF:x∉L.forbidden:=fun he=>(hX hxX).2 ((hOnlyM x hxN hxM he).symm ▸ hh.2)
  have hxU:x∈U:=hNU ⟨⟨hxN,hXW hxX⟩,fun he=>by
    rcases he with he|he
    · exact (hX hxX).2 ((mem_singleton_iff.1 he).symm ▸ hh.2)
    · exact hxF he⟩
  obtain ⟨y,hyN,hyH⟩:=mem_closure_iff_nhds.1 hh.2 N (hNo.mem_nhds hhN)
  have hHo:IsOpen H:=isOpen_hyperbolicComponent d a
  have hhH:h∉H:=by
    intro he
    obtain ⟨v,hvH,hvX⟩:=mem_closure_iff_nhds.1 hhX H (hHo.mem_nhds he)
    exact (hX hvX).2 (subset_closure hvH)
  have hHW:H⊆W:=fun v hv=>(actual_hyperbolic_component_inside_wake hd E
    (ha.hasAttractingCycle hd) hrPar hA hB haW hv).1
  have hHF:H⊆L.forbiddenᶜ:=by
    intro v hv hF
    have hHyp:=connectedComponentIn_subset _ _ hv
    exact hyperbolic_not_parabolicReturn hd hHyp (L.forbidden_of_mem_M hd v
      (attracting_mem_multibrotSet hd hHyp) hF)
  have hyU:y∈U:=hNU ⟨⟨hyN,hHW hyH⟩,fun he=>by
    rcases he with he|he
    · exact hhH ((mem_singleton_iff.1 he) ▸ hyH)
    · exact hHF hyH he⟩
  have hHpc:IsPathConnected H:=hHo.isConnected_iff_isPathConnected.1 ⟨⟨a,haH⟩,isPreconnected_connectedComponentIn⟩
  let P:Path a x:=(hHpc.joinedIn a haH y hyH).somePath.trans (hU.joinedIn y hyU x hxU).somePath
  have hPfor:range P⊆L.forbiddenᶜ:=by
    dsimp[P]
    rw[Path.trans_range]
    exact union_subset ((range_subset_iff.2 (hHpc.joinedIn a haH y hyH).somePath_mem).trans hHF)
      ((range_subset_iff.2 (hU.joinedIn y hyU x hxU).somePath_mem).trans hUsafe)
  have hSafe(u:ℂ)(hu:‖u‖=1)(hPer:u^(d^p)=u)(t:unitInterval):
      P t∉forbiddenPeriodicPhaseSet d hd p u:=
    L.safe_outside hd hp₀ hE (hPfor (mem_range_self t)) hu hPer
  obtain ⟨q,hq,s,c,z,C,D,hCD,hShort,hLink,hz,hPrim,hsH,hsC,hC,hD,hcW,hxL⟩:=
    actual_satellite_covers_center_low_chamber hd hp E hE ha hxM P (hX hxX).2 hSafe
  have hsr:s≠r:=by
    intro he
    exact actual_satellite_root_low_safe hd hq hz hPrim (he.symm ▸ hrPar)
  have hD1:D<C+1:=by linarith
  let G':=Cut E C D s
  let W':=Wake E C D s (parameterStrip E (1,(C+D)/2))
  have hLine':CutTopology.Line (multibrotSet d) G' s:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hC.2.2) (parameterStrip_lands_phase hd E hD.2.2)
  have hXG:X⊆G'ᶜ:=by
    intro v hv hg
    have he:v=s:=mem_singleton_iff.1 (hLine'.2 ▸ ⟨hKM (hX hv).1,hg⟩)
    exact (hX hv).2 (he.symm ▸ hsH)
  have hxW':x∈W':=hxL.2.resolve_right (hXG hxX)
  have hAll:X⊆W':=by
    have h:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hxX hXG
    rwa[←connectedComponentIn_eq hxW'] at h
  have haP:a∈attractingPeriodLocus d p:=⟨0,ha,by rw[ha.multiplier_zero hd,norm_zero];norm_num⟩
  have hcP:c∈attractingPeriodLocus d (p*q):=⟨0,hLink.hb,by rw[hLink.hb.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨_,hParOut,_⟩:=actual_named_satellite_wake_separation hd hq E hE hz hPrim haP hcP hsH hsC
    hCD hD1 hC hD hcW
  obtain ⟨_,_,hDis,_,_,_⟩:=parameter_ray_pair_two_components hd E hCD hD1
    (parameterStrip_lands_phase hd E hC.2.2) (parameterStrip_lands_phase hd E hD.2.2)
  have hOut:Disjoint H W':=hDis.symm.mono_left hParOut
  have hHM:H⊆multibrotSet d:=subset_closure.trans (hyperbolicComponent_closure_subset_multibrot hd a)
  have hrNot:r∉H:=by intro he;exact hyperbolic_not_parabolicReturn hd (connectedComponentIn_subset _ _ he) hrPar
  have hChild:=actual_nested_closed_limb_wake hd E hA hB hC.2.2 hD.2.2
    (H:=H) isPreconnected_connectedComponentIn hHM haH hsH hrNot hr hsr.symm hOut
  have haWakeEq:Wake E A B r a=W:=by unfold W Wake;exact (connectedComponentIn_eq haW).symm
  rw[haWakeEq] at hChild
  exact ⟨q,hq,s,c,z,C,D,hCD,hD1,hLink,hz,hPrim,hsH,hsC,hsr,hC,hD,hcW,hAll hbX,hChild⟩

end GeneralMultibrot.ActualNoDecorationWholeWake
