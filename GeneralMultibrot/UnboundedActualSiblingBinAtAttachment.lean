/- Every actual conformal boundary angle over the positive satellite
multiplier has one literal adjacent bin. Both actual bounding parameter
rays and the true child center are produced, with all physical choices
constructed from the named multiplier component. -/
module
public import GeneralMultibrot.UnboundedActualSiblingRadialPath
public import GeneralMultibrot.UnboundedActualSiblingPair
public import GeneralMultibrot.ActualSatelliteExistence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingBinAtAttachment
open CriticalValueBlaschkeMotion UnboundedActualSiblingRadialPath UnboundedActualSlowPortraitRays
open UnboundedActualSiblingPair UnboundedActualSiblingDigitSystem UnboundedSiblingAnglesGeneral
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualRayReturnOrder ActualOrbitPortraitUnlink
open CenterPhaseDynamics CenterContactDynamics CenterPhaseJordan UnboundedActualCenterWind
open ActualDynamicalBoettcher ActualParameterBoettcher ParameterRaysCore ExteriorCovering
open ActualDynamicalSectorSeparation ActualRayStripPullback ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualRepellingColandingLocus FatouComponentCover
set_option maxHeartbeats 3500000

theorem phase_positive_primitive (q:ℕ)(hq:0<q):IsPrimitiveRoot (phaseAngle (1/(q:ℝ))) q:=by
  have hqC:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
  convert Complex.isPrimitiveRoot_exp q hq.ne' using 1
  unfold phaseAngle
  congr 1
  push_cast
  field_simp [hqC]

theorem actual_bin_for_attachment {k p q n:ℕ}(hk:0<k)(hp:2≤p)(hq:2≤q)
    (E:ExteriorData (k+1))(hE:∀c,E.chart c=parameterPhi (k+1) (by omega) c)
    {c₀ r₀:ℂ}(hc₀:IsCenter (k+1) c₀ p)(A:HyperbolicMultiplierChart (k+1) p c₀)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hFInj:InjOn F (closedBall 0 1))
    (hImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus (k+1)) c₀))
    (hRel:∀η∈closedBall (0:ℂ) 1,∃ b,PeriodicPointOfPeriod (k+1) (F η) b p∧cycleMultiplier (k+1) (F η) b p=η^k)
    (hF1:F 1=r₀)(hr₀:r₀∈parabolicReturnParameters (k+1) n)
    (G:MarkedPhaseFamily (k+1) p c₀)
    {α β:ℝ}(hAB:α<β)(hB1:β<α+1)(hHalf:β-α≤1/2)
    (hPA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r₀))
    (hPB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r₀))
    (hWake:c₀∈connectedComponentIn (actualClosedParameterRay E α r₀∪actualClosedParameterRay E β r₀)ᶜ
      (parameterStrip E (1,(α+β)/2)))
    (hDA:Tendsto (fun t=>physicalStrip (by omega:2≤k+1) c₀ (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hDB:Tendsto (fun t=>physicalStrip (by omega:2≤k+1) c₀ (t,β)) (𝓝[>]0) (𝓝 (G.H 1 1)))
    (hAP:(phaseAngle α)^( (k+1)^p)=phaseAngle α)
    (hMark:G.H 1 1∈phaseContacts (k+1) c₀ p 1)(hμ:cycleMultiplier (k+1) c₀ (G.H 1 1) p≠0)
    (hOnly:∀z∈centerMarks (k+1) c₀,z∈connectedComponentIn
      (actualClosedRay (by omega:2≤k+1) c₀ α (G.H 1 1)∪actualClosedRay (by omega:2≤k+1) c₀ β (G.H 1 1))ᶜ
      (physicalStrip (by omega:2≤k+1) c₀ (1,(α+β)/2))→z=c₀)
    (D:Digits (k+1) p (by omega) c₀ G α β)(hMono:StrictMono D.a)
    {η:ℂ}(hη:‖η‖=1)(hηP:η^k=phaseAngle (1/(q:ℝ))):
    ∃ j:Fin k,∃ c:ℂ,IsCenter (k+1) c (p*q)∧
      F η∈closure (connectedComponentIn (hyperbolicLocus (k+1)) c)∧
      let a:=D.a ⟨j.val,by omega⟩
      let b:=D.a ⟨j.val+1,by omega⟩
      let u:=gam (k+1) p a b q q
      let v:=gam (k+1) p a b q (q-1)
      u∈Ioo α β∧v∈Ioo α β∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle u)) (𝓝[>]0) (𝓝 (F η))∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle v)) (𝓝[>]0) (𝓝 (F η))∧
      c∈connectedComponentIn (actualClosedParameterRay E u (F η)∪actualClosedParameterRay E v (F η))ᶜ
        (parameterStrip E (1,(u+v)/2)):=by
  have hd:2≤k+1:=by omega
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  let H:=connectedComponentIn (hyperbolicLocus (k+1)) c₀
  have hcP:c₀∈attractingPeriodLocus (k+1) p:=⟨0,hc₀,by rw [hc₀.multiplier_zero hd,norm_zero];norm_num⟩
  have hηD:η∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hη.le
  obtain ⟨b,hbP,hbM⟩:=hRel η hηD
  have hPrim:IsPrimitiveRoot (cycleMultiplier (k+1) (F η) b p) q:=hbM.symm ▸ hηP.symm ▸ phase_positive_primitive q hq0
  have hbMu:‖cycleMultiplier (k+1) (F η) b p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hq0.ne'
  have hMne:cycleMultiplier (k+1) (F η) b p≠1:=by
    intro he
    have hh:=(hPrim.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    have hq1:=Nat.le_of_dvd (by norm_num:0<1) hh
    omega
  have hbCl:=A.neutral_boundary_phase_closure hd hcP hF hEq hη hbP hbMu.le
  let m:=minimalPeriod (criticalIter (k+1) (F η)) b
  have hbE:ExactPeriodicPoint (k+1) (F η) b m:=periodicPoint_minimalPeriod hbP
  have hm:p=m:=by
    rcases exact_period_of_neutral_phase_closure hbE hbP hbCl with he|⟨l,hl,hPrim',hEq'⟩
    · exact he
    · apply False.elim
      apply hMne
      rw [hEq',cycleMultiplier_multiple hbE.periodic,hPrim'.pow_eq_one]
  have hb:ExactPeriodicPoint (k+1) (F η) b p:=hm.symm ▸ hbE
  obtain ⟨c',hc',hR'⟩:=actual_satellite_component_exists hd hq hb hPrim
  obtain ⟨c,⟨hcMem,hc⟩,_⟩:=hyperbolicComponent_unique_center hd hc'
  have hRC:F η∈closure (connectedComponentIn (hyperbolicLocus (k+1)) c):=by
    rw [←connectedComponentIn_eq hcMem];exact hR'
  have hr:F η∈closure H:=by rw [←hImg];exact ⟨η,hηD,rfl⟩
  have hrM:F η∈multibrotSet (k+1):=hyperbolicComponent_closure_subset_multibrot hd c₀ hr
  have hrne:F η≠r₀:=by
    intro he
    have hη1:η=1:=hFInj hηD (by simp) (he.trans hF1.symm)
    apply hMne
    rw [hbM,hη1,one_pow]
  obtain ⟨M,C,hC,hC0,hCM,hApproach⟩:=actual_positive_radial_path hk hp hq hc₀ A hF hEq hη hηP
  let s₀:Ico (0:ℝ) 1:=⟨0,by norm_num⟩
  have hC0':(C s₀:ℂ)=c₀:=hC0
  obtain ⟨P⟩:=M.exists_slow_radial_portrait hk hp0 hq C hC hCM
  have hTransport {c':ℂ}(he:c'=c₀):∃ G':MarkedPhaseFamily (k+1) p c',∃ D':Digits (k+1) p hd c' G' α β,G'.H=G.H∧D'.a=D.a:=by
    subst c';exact ⟨G,D,rfl,rfl⟩
  obtain ⟨G',D',hGH,hDD⟩:=hTransport hC0'
  have hc0':IsCenter (k+1) (C s₀:ℂ) p:=by rwa [hC0']
  have hMono':StrictMono D'.a:=by rwa [hDD]
  obtain ⟨j,a,b',hj,hA',hB',haB,hWidth,hRes,hRay⟩:=actual_slow_portrait_rays hk hp hq E hE M C hC hCM P s₀ rfl hc0' G' hAB hB1 D' hMono' hrM hApproach
  have hA:a=D.a ⟨j,by omega⟩:=by rw [hA',hDD]
  have hB:b'=D.a ⟨j+1,by omega⟩:=by rw [hB',hDD]
  have hWords(l:ℕ)(hl:l∈Icc (1:ℕ) q):gam (k+1) p a b' q l∈Ioo α β:=by
    let i:Fin q:=⟨q-l,by have:=hl.1;omega⟩
    have he:q-i.val=l:=by dsimp [i];have:=hl.2;omega
    simpa only [he] using (hRay i).1
  let i₀:Fin q:=⟨0,hq0⟩
  let z:ℂ:=(P.D i₀ s₀).z
  have hz:z∈closure (phaseFatou (k+1) c₀ 1):=by
    have he:phaseFatou (k+1) (C s₀:ℂ) 1=fatouComponent (k+1) (C s₀:ℂ) (C s₀:ℂ):=by unfold phaseFatou;rw [iterate_one];congr 1;change (0:ℂ)^(k+1)+(C s₀:ℂ)=C s₀;rw [zero_pow (by omega:k+1≠0),zero_add]
    rw [←hC0',he]
    exact (P.Ddata i₀ s₀).2.2.2.2.2.2.2.1
  have hγ:gam (k+1) p a b' q q∈landingAngles (k+1) hd c₀ z:=by
    have he:=(hRay i₀).2.1 s₀
    change Tendsto (DynamicalRays.rayPt (fun t=>globalChi (k+1) hd t.1 t.2) c₀ (phaseAngle (gam (k+1) p a b' q q))) (𝓝[>]0) (𝓝 z)
    simpa only [i₀,Nat.sub_zero,hC0'] using he
  have hRoot:=(hRay i₀).2.2
  dsimp only [i₀,Fin.val_mk,Nat.sub_zero] at hRoot
  have hPair:=actual_sibling_pair_from_bin hd hp hq E hE hc₀ hc hr₀ hr hrne hRC hb hPrim G hAB hB1 hHalf hPA hPB hWake hDA hDB hAP hMark hμ hOnly haB hWords hz hγ hRoot
  refine ⟨⟨j,hj⟩,c,hc,hRC,?_⟩
  dsimp only
  rw [←hA,←hB]
  exact ⟨hWords q ⟨by omega,le_rfl⟩,hWords (q-1) ⟨by omega,by omega⟩,hPair⟩

end GeneralMultibrot.UnboundedActualSiblingBinAtAttachment
