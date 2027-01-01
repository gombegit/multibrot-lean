/-
Private degree-general Multibrot. Every actual satellite portrait
of a finite-cut indistinguishable repelling pair yields a genuine
physical one-stage parameter Link and common actual closed limb.
The true shortest global characteristic pair is selected from
the complete source orbit. No asserted nested-copy identification.
-/
module
public import GeneralMultibrot.ActualSatellitePortraitWakeRoot
public import GeneralMultibrot.ActualStrongPairedSatelliteCensus
public import GeneralMultibrot.ActualCharacteristicGapWidth

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualSatellitePortraitWakeRoot
open GeneralMultibrot.ActualCharacteristicCenterRealization
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.UnboundedActualDelayChain
namespace GeneralMultibrot.ActualPairedSatellitePortraitLink
set_option maxHeartbeats 1800000

/-- Physical parameter Link at any marked true global satellite
orbit of either source member, and a common closed limb of the
indistinguishable pair. -/
theorem actual_paired_satellite_pose_link {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b x:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)(hx:ExactPeriodicPoint d a x p)
    {θ φ:ℝ}(hθ:θ∈landingAngles d hd a x)(hφ:φ∈landingAngles d hd a x)
    (hne:phaseAngle θ≠phaseAngle φ)
    (hPer:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hMin:∀j:ℕ,0<j→(phaseAngle θ)^(d^j)=phaseAngle θ→p*q≤j):
    ∃ u v r z:ℂ,∃ A B:ℝ,Link d p q u v∧A<B∧B-A<1/2∧
      PeriodicLanded E r (phaseAngle A)∧PeriodicLanded E r (phaseAngle B)∧
      (phaseAngle A)^(d^(p*q))=phaseAngle A∧
      (∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)∧
      ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) q∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) u)∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) v)∧
      v∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      a∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      b∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      a∈Limb E A B r (parameterStrip E (1,(A+B)/2))∧
      b∈Limb E A B r (parameterStrip E (1,(A+B)/2))∧
      ∃ i<p,A∈landingAngles d hd a (orbitPoint d a x i)∧B∈landingAngles d hd a (orbitPoint d a x i) := by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  have hRep:1<‖cycleMultiplier d a x p‖:=ha.2.1 x p hx.periodic
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRepN,hcU,hSm,hEx,hAvoid⟩:=
    actual_repelling_characteristic_sector hd ha.1 hx hRep hn hθ hφ hne hPer hMin
  let y:=orbitPoint d a x i
  have hy:ExactPeriodicPoint d a y p:=exact_periodic_shift hx i
  have hyNe:y≠0:=by
    intro h
    have he:=ha.2.1 y p hy.periodic
    have hμ0:(cycleMultiplier d a y p)=0:=(cycleMultiplier_eq_zero_iff hd a y p).2
      ⟨0,hx.1,by simpa using h⟩
    rw [hμ0,norm_zero] at he
    linarith
  have hWidth:=shortest_actual_gap_lt_inv_degree hd ha.1 hyNe hAB hB1 hA hB
    (fun α β hα hβ hlt h1=>hSm 0 α β (by simpa using hα) (by simpa using hβ) hlt h1)
  have hShort:B-A<1/2:=hWidth.trans_le (div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by exact_mod_cast hd))
  obtain ⟨r,hrM,hrP,hrA,hrB,haW,hAll⟩:=
    actual_shortest_portrait_parameter_wake_general hd E hE ha.1 hAB hB1 hn hA hB hAP hBP hFix hRepN hSm
      (fun j α hα=>(hEx j α hα).1)
  have hAL:PeriodicLanded E r (phaseAngle A):=⟨norm_phaseAngle A,⟨p*q,hn,hAP⟩,hrA⟩
  have hBL:PeriodicLanded E r (phaseAngle B):=⟨norm_phaseAngle B,⟨p*q,hn,hBP⟩,hrB⟩
  obtain ⟨u,v,z,hLink,hz,hPrim,hru,hrv,hvW,haL,D,hDr,hDg,hDA,hDB⟩:=
    actual_satellite_portrait_parameter_link hd hq E hE ha hy hAB hShort hA hAP hAM hrP hAL hBL haW hAll
  let G:=Cut E A B r
  have hLine:CutTopology.Line (multibrotSet d) G r:=by
    unfold G Cut
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA hrB
  have haOff:a∉G:=connectedComponentIn_subset _ _ haW
  have hbOff:b∉G:=by
    intro h
    have he:b∈multibrotSet d∩G:=⟨hb.1,h⟩
    rw [hLine.2] at he
    rw [mem_singleton_iff.1 he] at hb
    obtain ⟨w,hw,hμ⟩:=hrP
    have hs:=hb.2.1 w (p*q) hw
    rw [hμ,norm_one] at hs
    exact (lt_irrefl _ hs)
  have hbW:b∈Wake E A B r (parameterStrip E (1,(A+B)/2)):=by
    change b∈connectedComponentIn Gᶜ _
    have haW':a∈connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2)):=haW
    rw [connectedComponentIn_eq haW']
    have hfin:(multibrotSet d∩G).Finite:=by rw [hLine.2];exact finite_singleton r
    exact hCut G hLine.1 hfin haOff hbOff
  exact ⟨u,v,r,z,A,B,hLink,hAB,hShort,hAL,hBL,hAP,hAM,hz,hPrim,hru,hrv,hvW,haW,hbW,haL,
    ⟨hb.1,Or.inl hbW⟩,i,hi,hA,hB⟩

end GeneralMultibrot.ActualPairedSatellitePortraitLink
