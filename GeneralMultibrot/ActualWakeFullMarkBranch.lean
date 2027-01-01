/-
The exact repelling characteristic landing branches are holomorphic
on the whole open wake, including unrelated multiplier-one parameters.
Canonical point = actual ray limit; local removability + positive-height
maximum modulus certify it. True orbit period and co-landing persist on
the connected full wake, not just punctures.
-/
module
public import GeneralMultibrot.ActualWakeInteriorMarkExtension
public import GeneralMultibrot.ActualWakeHyperbolicSupport
public import GeneralMultibrot.ActualWakeSatelliteCharacteristic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualWakeInteriorMarkExtension GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualWakeSatelliteCharacteristic
open GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualSatelliteClosedLimb
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualSectorJordanApproach
namespace GeneralMultibrot.ActualWakeFullMarkBranch
set_option maxHeartbeats 1800000

theorem actual_wake_full_mark_branch {d n:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {u v:ℂ}(hu:‖u‖=1)(hn:0<n)(hP:u^(d^n)=u)
    {U:Set ℂ}(hUo:IsOpen U)
    (hUT:U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n u v):
    ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y U∧∀c∈U,
      PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖∧
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n)
        (𝓝[>] 0) (𝓝 (Y c)):=by
  classical
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  let S:=parabolicReturnParameters d n
  let D:=LandingDomain d φ u n
  let good(c y:ℂ):Prop:=PeriodicPointOfPeriod d c y n∧1<‖cycleMultiplier d c y n‖∧
    Tendsto (actualPeriodicRay d χ c u n) (𝓝[>] 0) (𝓝 y)
  obtain ⟨Y,hYa,hYs⟩:=analytic_periodic_landing_actual hd E hE hu hn hP
  have hLocal(c:ℂ)(hc:c∈U):∃V:Set ℂ,V∈𝓝 c∧∃Y':ℂ→ℂ,
      AnalyticOnNhd ℂ Y' V∧∀ c'∈V,good c' (Y' c'):=by
    by_cases h:c∈S
    · obtain ⟨z,hz,hμ⟩:=h
      have hcM:=neutral_mem_multibrotSet hd ⟨n,z,hz,by rw [hμ,norm_one]⟩
      obtain ⟨δ,hδ,Y',hYa',hYp,hYl⟩:=actual_wake_interior_mark_extends hd E hE hu hn hP hUo hUT hc hcM
      exact ⟨ball c δ,ball_mem_nhds _ hδ,Y',hYa',fun b hb=>⟨(hYp b hb).1,(hYp b hb).2,hYl b hb⟩⟩
    · have hDo:IsOpen D:=actual_landingDomain_open hd E hE hu hn hP
      exact ⟨D,hDo.mem_nhds (hUT ⟨hc,h⟩).1,Y,hYa,hYs⟩
  have hExist(c:ℂ)(hc:c∈U):∃y,good c y:=by
    obtain ⟨V,hV,Y',hYa',hYp⟩:=hLocal c hc
    exact ⟨Y' c,hYp c (mem_of_mem_nhds hV)⟩
  let F:ℂ→ℂ:=fun c=>if h:c∈U then Classical.choose (hExist c h) else 0
  have hF(c:ℂ)(hc:c∈U):good c (F c):=by
    rw [show F c=Classical.choose (hExist c hc) from dif_pos hc]
    exact Classical.choose_spec (hExist c hc)
  refine ⟨F,?_,hF⟩
  intro c hc
  obtain ⟨V,hV,Z,hZa,hZp⟩:=hLocal c hc
  have hEq:F=ᶠ[𝓝 c] Z:=by
    filter_upwards [hV,hUo.mem_nhds hc] with b hbV hbU
    exact tendsto_nhds_unique (hF b hbU).2.2 (hZp b hbV).2.2
  exact (hZa c (mem_of_mem_nhds hV)).congr hEq.symm

theorem actual_wake_full_mark_period_consistent {d n p:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {u v:ℂ}(hu:‖u‖=1)(hn:0<n)(hPu:u^(d^n)=u)
    {U:Set ℂ}(hUo:IsOpen U)(hUc:IsPreconnected U)
    (hUT:U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n u v)
    {a x:ℂ}(ha:a∈U)(hx:ExactPeriodicPoint d a x p)
    (hL:Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u n) (𝓝[>] 0) (𝓝 x)):
    ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y U∧Y a=x∧∀c∈U,
      ExactPeriodicPoint d c (Y c) p∧1<‖cycleMultiplier d c (Y c) n‖∧
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n) (𝓝[>] 0) (𝓝 (Y c)):=by
  obtain ⟨Y,hYa,hYs⟩:=actual_wake_full_mark_branch hd E hE hu hn hPu hUo hUT
  have hYx:Y a=x:=tendsto_nhds_unique (hYs a ha).2.2 hL
  have hYM(c:ℂ)(hc:c∈U):cycleMultiplier d c (Y c) n≠1:=by
    intro h
    have e:=(hYs c hc).2.1
    rw [h,norm_one] at e;exact (lt_irrefl _ e)
  have hPersist(m:ℕ){c₀:ℂ}(hc₀:c₀∈U)(h0:orbitPoint d c₀ (Y c₀) m=Y c₀):
      ∀c∈U,orbitPoint d c (Y c) m=Y c:=by
    let Z:ℂ→ℂ:=fun c=>orbitPoint d c (Y c) m
    have hY:ContinuousOn Y U:=hYa.continuousOn
    have hZ:ContinuousOn Z U:=(continuous_orbitPoint_joint d m).continuousOn.comp
      (continuousOn_id.prodMk hY) (fun _ _=>mem_univ _)
    have hZF(c:ℂ)(hc:c∈U):orbitPoint d c (Z c) n=Z c:=by
      dsimp [Z]
      rw [←orbitPoint_add,add_comm n m,orbitPoint_add,(hYs c hc).1.2]
    have he:=continuous_periodic_marks_agree hUo hUc hY hZ
      (fun c hc=>(hYs c hc).1.2) hZF hYM hc₀ h0.symm
    exact fun c hc=>(he hc).symm
  have hAll:=hPersist p ha (by rw [hYx];exact hx.periodic.2)
  refine ⟨Y,hYa,hYx,?_⟩
  intro c hc
  let l:=minimalPeriod (criticalIter d c) (Y c)
  have hl:ExactPeriodicPoint d c (Y c) l:=periodicPoint_minimalPeriod ⟨hx.1,hAll c hc⟩
  have he:=hPersist l hc hl.periodic.2 a ha
  rw [hYx] at he
  have hlp:l∣p:=hl.2 ▸ (show IsPeriodicPt (criticalIter d c) p (Y c) from hAll c hc).minimalPeriod_dvd
  have hpl:p∣l:=by rw [←hx.2];exact (show IsPeriodicPt (criticalIter d a) l x from he).minimalPeriod_dvd
  exact ⟨(Nat.dvd_antisymm hlp hpl) ▸ hl,(hYs c hc).2.1,(hYs c hc).2.2⟩

end GeneralMultibrot.ActualWakeFullMarkBranch
