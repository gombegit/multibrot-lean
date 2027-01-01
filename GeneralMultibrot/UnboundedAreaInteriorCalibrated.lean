/- The canonical old-period branch selected by the physical root
germ has the same multiplier as the actual critical-value Fatou
boundary contact, after an exact cycle shift. Thus its winding
is calibrated by the genuine degree-d cylinder, not a model. -/
module
public import GeneralMultibrot.UnboundedAreaPhysicalAssembly
public import GeneralMultibrot.UnboundedAreaInteriorMark
public import GeneralMultibrot.UnboundedAreaLogCalibration
public import GeneralMultibrot.UnboundedActualDiskParentContact
public import GeneralMultibrot.ActualMixedCapMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaPhysicalAssembly GeneralMultibrot.UnboundedAreaInteriorMark
open GeneralMultibrot.UnboundedAreaLog GeneralMultibrot.UnboundedAreaLogCalibration
open GeneralMultibrot.UnboundedAreaBetaDefect GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedActualDiskParentContact GeneralMultibrot.UnboundedCenterOmission
open GeneralMultibrot.ActualOddClampMark GeneralMultibrot.ActualMixedCapMark GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualSatelliteNoSecondChildLimit GeneralMultibrot.ActualSatelliteContactMarkMatching
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.UnboundedAreaInteriorCalibrated
set_option maxHeartbeats 2800000

lemma areaMap_eqOn_multiplier {k:ℕ}{m m':ℂ→ℂ}{β:ℂ→ℝ}{E:ℂ→ℂ→ℂ}
    (h:AreaMap k m β E)(he:EqOn m m' (ball 0 1)):AreaMap k m' β E:=by
  refine ⟨h.beta_gt,h.beta_cont,h.diff,h.ne,?_,?_,h.cont⟩
  · intro w hw z hz
    rw [←he hw];exact h.scale w hw z hz
  · intro w hw z z' hz hz' j hE
    rw [←he hw] at hE
    exact h.inj w hw z z' hz hz' j hE

theorem actual_interior_calibrated_area {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c b:ℂ}(hc:IsCenter d c (p*k))(AC:HyperbolicMultiplierChart d (p*k) c)
    {F Ψ:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hFEq:EqOn F AC.ψ (ball 0 1))
    (hInj:InjOn F (closedBall 0 1))(hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d (F 1) b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d (F 1) b p) k)
    {r D:ℝ}(hr:0<r)(hr1:r≤1/2)(hD:0≤D)
    (hΨEq:EqOn Ψ AC.ψ (ball 0 1))
    {U Y:ℂ→ℂ}(hU:AnalyticOnNhd ℂ U (ball 1 r))(hY:AnalyticOnNhd ℂ Y (ball 1 r))
    (hU1:U 1=b)(hY1:Y 1=0)
    (hUL:∀w∈ball (1:ℂ) r,ExactPeriodicPoint d (Ψ w) (U w) p∧
      cycleMultiplier d (Ψ w) (U w) p=cycleMultiplier d (F 1) b p*exp (Y w/(k:ℂ)^2))
    (hYB:∀w∈ball (1:ℂ) r,‖Y w‖≤D*‖w-1‖):
    ∃ W Z:ℂ→ℂ,∃β:ℂ→ℝ,
    AnalyticOnNhd ℂ W (ball 0 1)∧EqOn W U (ball 1 r∩ball 0 1)∧
    AnalyticOnNhd ℂ Z (ball 0 1)∧EqOn Z Y (ball 1 r∩ball 0 1)∧
    (∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ w) (W w) p∧
       1<‖cycleMultiplier d (Ψ w) (W w) p‖∧
       cycleMultiplier d (Ψ w) (W w) p=cycleMultiplier d (F 1) b p*exp (Z w/(k:ℂ)^2))∧
    1≤betaBound d∧∀w∈ball (0:ℂ) 1,1<β w∧β w≤betaBound d/(1-‖w‖)∧
      ‖Z w‖^2≤2*Real.log (β w)*(Z w).re:=by
  let n:=p*k
  have hp:=hb.1
  have hn:0<n:=Nat.mul_pos hp (by omega)
  have hn2:2≤n:=by dsimp[n];nlinarith
  have hpN:p<n:=by dsimp[n];nlinarith
  have hcA:c∈attractingPeriodLocus d n:=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  have hCmem:c∈connectedComponentIn (hyperbolicLocus d) c:=mem_connectedComponentIn ⟨n,0,hc.periodic,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  have hZero:attractingMultiplier d n c=0:=
    (attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num)).trans (hc.multiplier_zero hd)
  have hCenter:AC.center=c:=(AC.center_unique hd hCmem hZero).symm
  have hHE(w:ℂ)(hw:w∈ball (0:ℂ) 1):AC.ψ w∈attractingPeriodLocus d n:=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hCmem hcA (AC.ψ_maps hw)
  let w₀:ℂ:=((1-r/2:ℝ):ℂ)
  have hw₀:w₀∈ball (1:ℂ) r∩ball 0 1:=by
    constructor
    · rw [mem_ball_iff_norm,show w₀-1=((-(r/2):ℝ):ℂ) by dsimp[w₀];push_cast;ring,Complex.norm_real,Real.norm_of_nonpos (by linarith)];linarith
    · rw [mem_ball_zero_iff,show ‖w₀‖=1-r/2 by dsimp[w₀];rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]];linarith
  have hU₀:ExactPeriodicPoint d (AC.ψ w₀) (U w₀) p:=hΨEq hw₀.2 ▸ (hUL w₀ hw₀.1).1
  obtain ⟨W,hW,hW0,hWP⟩:=actual_periodic_branch_on_component_chart hd AC hw₀.2 hU₀
  have hWR(w:ℂ)(hw:w∈ball (0:ℂ) 1):1<‖cycleMultiplier d (AC.ψ w) (W w) p‖:=old_cycle_repelling hd hpN (hHE w hw) (hWP w hw)
  let V:=ball (1:ℂ) r∩ball 0 1
  have hLoc:EqOn W U V:=by
    have h:=continuous_moving_simple_periodic_agreement ((convex_ball (1:ℂ) r).inter (convex_ball 0 1)).isPreconnected
      (AC.ψ_analytic.continuousOn.mono inter_subset_right) (hU.continuousOn.mono inter_subset_left)
      (hW.continuousOn.mono inter_subset_right)
      (fun w hw=>by rw [←hΨEq hw.2];exact (hUL w hw.1).1.periodic.2)
      (fun w hw=>(hWP w hw.2).periodic.2)
      (fun w hw=>by intro he;have h:=hWR w hw.2;rw [he,norm_one] at h;exact (lt_irrefl _ h))
      hw₀ hW0.symm
    exact h.symm
  have hWlim:Tendsto W (𝓝[ball (0:ℂ) 1] 1) (𝓝 b):=by
    have hT: Tendsto U (𝓝[ball (0:ℂ) 1] 1) (𝓝 b):=by rw [←hU1];exact (hU 1 (mem_ball_self hr)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds :𝓝[ball (0:ℂ) 1] 1≤𝓝 1) (ball_mem_nhds 1 hr)] with w hw hwr
    exact (hLoc ⟨hwr,hw⟩).symm
  have hContact:=actual_satellite_center_has_contact hd hk E hE hc hRoot hb hPrim
  obtain ⟨j,hj,hWcontact⟩:=actual_parent_disk_starts_contact hd hk E hE hc hContact hRoot hb hPrim AC hF hFEq hInj rfl
    hW.continuousOn hWP (a:=0) (by simpa [orbitPoint_zero] using hWlim)
  obtain ⟨q,g,hq,hgN,hgD,hqRep,hQ,_⟩:=actual_center_contact_classification hd hc hContact
  have hWc:W 0=orbitPoint d c q j:=by rw [hQ] at hWcontact;exact mem_singleton_iff.1 hWcontact
  have hWcP:ExactPeriodicPoint d c (W 0) p:=by rw [←hCenter,←AC.ψ_zero];exact hWP 0 (mem_ball_self one_pos)
  have hg:g=p:=((hWc ▸ hWcP).2.symm.trans (exact_periodic_shift hq j).2).symm
  subst g
  let i:ℕ:=((1%p+p)-j%p)%p
  have hi:(i+j)%p=1%p:=by
    dsimp[i]
    have hJ:=Nat.mod_lt j hp
    have he:1%p+p-j%p+j%p=1%p+p:=by omega
    calc
      ((1%p+p-j%p)%p+j)%p=(1%p+p-j%p+j)%p:=Nat.mod_add_mod _ _ _
      _=(1%p+p-j%p+j%p)%p:=(Nat.add_mod_mod _ _ _).symm
      _=(1%p+p)%p:=by rw [he]
      _=1%p:=by simp [Nat.add_mod]
  let W':ℂ→ℂ:=fun w=>orbitPoint d (AC.ψ w) (W w) i
  have hW'a:AnalyticOnNhd ℂ W' (ball 0 1):=
    (ActualOrbitHighRayMotion.moving_marked_orbit_holo AC.ψ_analytic.differentiableOn hW.differentiableOn i).analyticOnNhd isOpen_ball
  have hW'P(w:ℂ)(hw:w∈ball (0:ℂ) 1):ExactPeriodicPoint d (AC.ψ w) (W' w) p:=exact_periodic_shift (hWP w hw) i
  have hMu(w:ℂ)(hw:w∈ball (0:ℂ) 1):cycleMultiplier d (AC.ψ w) (W' w) p=cycleMultiplier d (AC.ψ w) (W w) p:=
    cycleMultiplier_periodic_shift (hWP w hw).periodic i
  have hW'R(w:ℂ)(hw:w∈ball (0:ℂ) 1):1<‖cycleMultiplier d (AC.ψ w) (W' w) p‖:=by rw [hMu w hw];exact hWR w hw
  have hW'0:W' 0=orbitPoint d c q 1:=by
    dsimp[W'];rw [AC.ψ_zero,hCenter,hWc,←orbitPoint_add,orbitPoint_mod_period hq.periodic (i+j),hi]
    exact (orbitPoint_mod_period hq.periodic 1).symm
  have hW'C:W' 0∈phaseContacts d c n 1:=by rw [hQ,hW'0];exact mem_singleton _
  obtain ⟨hFr,_,_,α,_,_,_,hα,_,_,hαPer,_⟩:=actual_shared_center_boundary_rays hd hc hn2 hW'C
  have hW'Pc:ExactPeriodicPoint d AC.center (W' 0) p:=by rw [←AC.ψ_zero];exact hW'P 0 (mem_ball_self one_pos)
  have hW'Rc:1<‖cycleMultiplier d AC.center (W' 0) p‖:=by rw [←AC.ψ_zero];exact hW'R 0 (mem_ball_self one_pos)
  obtain ⟨V',hV',hV'0,hV'P,hV'Ray⟩:=actual_old_interior_mark hd hk AC hW'Pc hW'Rc (norm_phaseAngle α)
    hαPer (by rwa [hCenter])
  have hW'V:EqOn W' V' (ball 0 1):=continuous_moving_simple_periodic_agreement (convex_ball _ _).isPreconnected
    AC.ψ_analytic.continuousOn hW'a.continuousOn hV'.continuousOn (fun w hw=>(hW'P w hw).periodic.2)
    (fun w hw=>(hV'P w hw).1.periodic.2)
    (fun w hw=>by intro he;have h:=(hV'P w hw).2;rw [he,norm_one] at h;exact (lt_irrefl _ h))
    (mem_ball_self one_pos) hV'0.symm
  obtain ⟨hC,β,A,hArea,hB⟩:=actual_areaMap_from_physical_component hd hp hk hcA AC hW'a hW'P hW'R
    (by rwa [hCenter]) (norm_phaseAngle α) (by rwa [hCenter])
    (fun w hw=>(hW'V hw).symm ▸ hV'Ray w hw)
  let mm:=fun w=>cycleMultiplier d (AC.ψ w) (W w) p
  have hArea':AreaMap k mm β A:=areaMap_eqOn_multiplier hArea hMu
  have hmm:AnalyticOnNhd ℂ mm (ball 0 1):=
    fun w hw=>(analyticAt_cycleMultiplier_joint d p (AC.ψ w,W w)).comp_of_eq ((AC.ψ_analytic w hw).prod (hW w hw)) rfl
  have hML:∀w∈V,mm w=cycleMultiplier d (F 1) b p*exp (Y w/(k:ℂ)^2):=by
    intro w hw
    dsimp[mm];rw [←hΨEq hw.2,hLoc hw];exact (hUL w hw.1).2
  obtain ⟨Z,hZ,hZLoc,hZExp,hAreaZ⟩:=calibrated_interior_old_log (by omega:0<k)
    hPrim.pow_eq_one hArea' hmm hWR hr hr1 hC hD hY hY1 hML hYB hB
  refine ⟨W,Z,β,hW,hLoc,hZ,hZLoc,?_,hC,?_⟩
  · intro w hw;rw [hΨEq hw];exact ⟨hWP w hw,hWR w hw,hZExp w hw⟩
  · intro w hw;exact ⟨hArea.beta_gt w hw,hB w hw,hAreaZ w hw⟩
end GeneralMultibrot.UnboundedAreaInteriorCalibrated
