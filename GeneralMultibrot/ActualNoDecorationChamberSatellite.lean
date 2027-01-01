/- End-to-end source candidate: every genuine connectedness parameter
outside an actual period-p hyperbolic component closure in the SAME
physical period-p forbidden-cut chamber belongs to a true satellite
limb attached to that exact center. No independently chosen center or
MLC/tuning. Global coverage of all points of the original open wake by
such chambers/satellite cuts is separate. -/
module
public import GeneralMultibrot.ActualNoDecorationSameParent
public import GeneralMultibrot.ActualCharacteristicSector
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
public import GeneralMultibrot.ActualCharacteristicGapWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoDecorationLowChamber
open GeneralMultibrot.ActualNoDecorationRayCensus GeneralMultibrot.ActualNoDecorationSameParent
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.UnramifiedRaySwitch (PeriodicLanded)
namespace GeneralMultibrot.ActualNoDecorationChamberSatellite
set_option maxHeartbeats 3000000

theorem actual_satellite_covers_center_low_chamber
    {d p:ℕ}(hd:2≤d)(hp:2≤p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:IsCenter d a p)(hb:b∈multibrotSet d)
    (P:Path a b)
    (hOutside:b∉closure (connectedComponentIn (hyperbolicLocus d) a))
    (hSafe:∀u:ℂ,‖u‖=1→u^(d^p)=u→∀t:unitInterval,
      P t∉forbiddenPeriodicPhaseSet d hd p u):
    ∃q:ℕ,2≤q∧∃(r b' z:ℂ)(A B:ℝ),A<B∧B-A<1/2∧
      Link d p q a b'∧ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) q∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) b')∧
      PeriodicLanded E r (phaseAngle A)∧PeriodicLanded E r (phaseAngle B)∧
      b'∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      b∈Limb E A B r (parameterStrip E (1,(A+B)/2)):=by
  have hp₀:0<p:=by omega
  have hAllRep:=actual_low_chamber_outside_center_closure_repelling hd hp E hE ha P hOutside hSafe
  obtain ⟨Z,hZ,hZ0,hTrack,q,hq,θ,hθ,hθP,hθM⟩:=actual_low_cut_ray_census hd hp₀ E hE P ha
    (by rw[ha.multiplier_zero hd,norm_zero];norm_num) hb hSafe hAllRep
  have hEnd:ExactPeriodicPoint d b (Z 1) p:=P.target ▸ hTrack 1
  have hRep:=hAllRep _ hEnd
  let β:ℝ:=(d:ℝ)^p*θ
  have hβ:β∈landingAngles d hd b (Z 1):=by
    have h:=phase_lands_iterate hd hb hθ p
    rw[hEnd.periodic.2] at h
    exact h
  have hDiff:phaseAngle θ≠phaseAngle β:=by
    intro h
    have hPer:(phaseAngle θ)^(d^p)=phaseAngle θ:=by
      rw[←phaseAngle_pow]
      simpa only[β,Nat.cast_pow] using h.symm
    have h:=hθM p hp₀ hPer
    nlinarith
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hR,hSc,hMin,hEx,hOut⟩:=
    actual_repelling_characteristic_sector hd hb hEnd hRep (Nat.mul_pos hp₀ (by omega)) hθ hβ hDiff hθP hθM
  let y:=orbitPoint d b (Z 1) i
  have hy:ExactPeriodicPoint d b y p:=exact_periodic_shift hEnd i
  have hμ0:cycleMultiplier d b (Z 1) p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hBM:= (actual_orbit_angle_exact_period hd hb hEnd hμ0 (Nat.mul_pos hp₀ (by omega))
    hθ hθP hθM i hB).2
  obtain ⟨r,hr,hPar,hrA,hrB,hInside,hW⟩:=actual_shortest_portrait_parameter_wake_general hd E hE hb
    hAB hB1 (Nat.mul_pos hp₀ (by omega)) hA hB hAP hBP hFix hR hMin (fun j C hC=>(hEx j C hC).1)
  have hy0:y≠0:=fun he=>hμ0 ((cycleMultiplier_eq_zero_iff hd b (Z 1) p).2 ⟨i,hi,he⟩)
  have hWidth:=shortest_actual_gap_lt_inv_degree hd hb hy0 hAB hB1 hA hB
    (fun s t hs ht hst ht1=>by simpa using hMin 0 s t hs ht hst ht1)
  have hShort:B-A<1/2:=hWidth.trans_le (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  let W:unitInterval→ℂ:=fun t=>orbitPoint d (P t) (Z t) i
  have hWc:Continuous W:=(continuous_orbitPoint_joint d i).comp (P.continuous.prodMk hZ)
  have hWF(t:unitInterval):orbitPoint d (P t) (W t) p=W t:=by
    dsimp[W]
    rw[←orbitPoint_add,add_comm p i,orbitPoint_add,(hTrack t).periodic.2]
  have hWAtt:‖cycleMultiplier d (P 0) (W 0) p‖<1:=by
    dsimp[W]
    rw[cycleMultiplier_periodic_shift (hTrack 0).periodic,P.source,hZ0,ha.multiplier_zero hd,norm_zero]
    norm_num
  have hyW:W 1=y:=by dsimp[W,y];rw[P.target]
  have hWA:A∈landingAngles d hd b (W 1):=hyW.symm ▸ hA
  have hWY:ExactPeriodicPoint d b (W 1) p:=hyW.symm ▸ hy
  have hLA:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p*q,Nat.mul_pos hp₀ (by omega),hAP⟩,hrA⟩
  have hLB:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p*q,Nat.mul_pos hp₀ (by omega),hBP⟩,hrB⟩
  obtain ⟨b',z,hLink,hz,hPrim,hra,hrb',hb'W,hbL⟩:=
    actual_continued_satellite_wake_has_same_parent hd hp hq E hE ha P W hWc hWF hWAtt hb hWY hSafe
      hAB hShort hAP hAM hBM hWA hPar hLA hLB hInside hW
  exact ⟨q,hq,r,b',z,A,B,hAB,hShort,hLink,hz,hPrim,hra,hrb',hLA,hLB,hb'W,hbL⟩

end GeneralMultibrot.ActualNoDecorationChamberSatellite
