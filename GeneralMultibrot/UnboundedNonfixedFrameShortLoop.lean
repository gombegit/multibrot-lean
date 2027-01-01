/- Complete actual center-version short PLY loop from genuine
initial length (Prop10.7). Frame injection, arm length, marked
characteristic cap, physical filled return, and excluded spacing
disks are all independently derived. -/
module
public import GeneralMultibrot.UnboundedActualCenterCapPhysical
public import GeneralMultibrot.UnboundedActualFrameCharacteristicCap
public import GeneralMultibrot.UnboundedActualShortLoopNumbers
public import GeneralMultibrot.UnboundedActualBaseWireInj
public import GeneralMultibrot.UnboundedActualBaseLogVariation
public import GeneralMultibrot.UnboundedActualChainSideSeed
public import GeneralMultibrot.UnboundedNonfixedChainSideSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedActualCenterCapPhysical
open GeneralMultibrot.UnboundedActualFrameCharacteristicCap
open GeneralMultibrot.UnboundedActualShortLoopNumbers
open GeneralMultibrot.UnboundedActualFrameArmLength GeneralMultibrot.UnboundedActualBaseWireInj
open GeneralMultibrot.UnboundedActualArmMetric GeneralMultibrot.UnboundedActualBaseLogVariation
open GeneralMultibrot.UnboundedActualCenterShortLoop GeneralMultibrot.UnboundedActualCapLocalization
open GeneralMultibrot.UnboundedActualChainSideSeed GeneralMultibrot.UnboundedActualLemma111
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualCapSideSeed
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedPLYNetLoop (S₀ Sh)
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.UnboundedActualCenterArmLength GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualBaseWireNet
open GeneralMultibrot.CanonicalFullContinuum (exterior_pair_exists)
open GeneralMultibrot.UnboundedNonfixedChainSideSeed GeneralMultibrot.UnboundedNonfixedLemma111
namespace GeneralMultibrot.UnboundedNonfixedFrameShortLoop
set_option maxHeartbeats 3400000
variable [Deg:CuspDegree]

/-- True marked period-n center little-fill loop, length at most
exp(C_d sqrt(log(10Q))). The remaining length input is exactly the
genuine Prop10.7 (not an abstract loop hypothesis). -/
theorem actual_nonfixed_frame_short_loop {C C₁₀:ℝ} (hC:1≤C) (hC₁₀:0<C₁₀)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ Lmin B:ℝ,1≤Lmin∧1≤B∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→
      (∀i,F.F i=G.H (idx F.n i))→
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ (Q:ℕ),2≤Q→F.k≤Q→Chain Deg.d Q F.n c→Lmin≤Real.log (10*(Q:ℝ))→
      InitialLengthNF F G T C₁₀ (Real.log (10*(Q:ℝ)))→
      ∀ (L:LittleReturn Deg.d c F.n),ReturnGeom L→∀ (b:ℂ) (J:ℂ→ℂ) (V₀:Set ℂ),
      HybridGeom (a:=b) L J V₀→
      ∃ φ Θ:ℂ→ℂ,Ext (criticalIter Deg.d c '' littleFill L) φ Θ ∧
        ∃ γ:ℝ→ℂ,PwSmooth γ ∧
          MarkedLoop (criticalIter Deg.d c '' littleFill L∪otherCriticalValues Deg.d c F.n)ᶜ φ γ ∧
          len (criticalIter Deg.d c '' littleFill L∪otherCriticalValues Deg.d c F.n)ᶜ γ≤
            ENNReal.ofReal (Real.exp (B*Real.sqrt (Real.log (10*(Q:ℝ))))):=by
  obtain ⟨Lmin,X,hLmin,hX,hSeed⟩:=actual_nonfixed_chain_side_seed (Deg:=Deg) hC hC₁₀ E hE
  obtain ⟨Cb,hCb,hInj⟩:=actual_frame_base_wire_inj (Deg:=Deg) hC
  obtain ⟨K,hK,hLen⟩:=actual_frame_arm_length (Deg:=Deg) hC
  obtain ⟨A,B,hA,hB,hNumbers⟩:=actual_short_loop_numbers Deg.hd hCb hK hX.le
  obtain ⟨A',hA',hDisks⟩:=actual_center_excluded_disks (Deg:=Deg) hC
  refine ⟨Lmin,B,hLmin,hB,?_⟩
  intro F c hc G T hS hw hF hCon hPeriod hT hTau Q hQ hkQ hChain hLminQ hInitial L O b J V₀ Y
  have hp:1<F.n:=by change 1<F.k*F.nm;have :=F.two_le;have :=F.nm_pos;nlinarith
  have hi:idx F.n 1=1:=by
    rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp)]
    norm_num
  have hi0:idx F.n 0=0:=by simp [idx]
  have hC0:(phaseContacts Deg.d c F.n 0).Nonempty:=⟨F.P 0 0,by simpa [hi0] using hCon 0⟩
  have hMark:G.H 1 1∈phaseContacts Deg.d c F.n 1:=by
    have he:=(hT 1).A_eq 0 wire_zero
    rw [(hT 1).A_zero,neg_zero,exp_zero,hi] at he
    rw [←he,←hi];exact hCon 1
  obtain ⟨α,β,hαβ,hβ1,hαL,hβL,hαP,hβP,hNo,hCbase,hVo,hVb,hBphase,hOnly,hAvoid⟩:=
    actual_frame_characteristic_cap Deg.hd (by omega) hc hC0 G hMark
  have hαLand:α∈landingAngles Deg.d Deg.hd c (G.H (idx F.n 1) 1):=by
    rw [hi];simpa [landingAngles,physicalStrip_eq_angle_ray] using hαL
  have hβLand:β∈landingAngles Deg.d Deg.hd c (G.H (idx F.n 1) 1):=by
    rw [hi];simpa [landingAngles,physicalStrip_eq_angle_ray] using hβL
  have hSeed':=hSeed F c hc G T hS hT hw hF hCon hPeriod hTau Q hQ hChain hLminQ hInitial 1 hi α β hαβ hβ1 hαLand hβLand
    (by simpa only [hi] using hNo) (by simpa only [hi] using hCbase)
  let ℒ:=Real.log (10*(Q:ℝ))
  let ℓ:=K*Real.log (10*(F.k:ℝ))
  let ρ:=X*Real.sqrt ℒ+4
  let h:=⌈A*Real.sqrt ℒ⌉₊
  let r:=⌈2*ℒ^2⌉₊
  let V:=sectorBelow Deg.hd c α β 1 (G.H 1 1)
  let Pl:=connectedComponentIn (((criticalIter Deg.d c)^[(h+r)*F.n])⁻¹' V) (orbitPoint Deg.d c 0 1)
  have hℒ:1≤ℒ:=hLmin.trans hLminQ
  have hℓ0:0≤ℓ:=by
    dsimp [ℓ]
    have hkR:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hρ0:0≤ρ:=by dsimp [ρ];positivity
  have hDepth:2*(F.n:ℝ)*ℒ^2≤(r*F.n:ℕ):=by
    have hr:(2*ℒ^2)≤(r:ℝ):=Nat.le_ceil _
    have hh:=mul_le_mul_of_nonneg_right hr (show 0≤(F.n:ℝ) by positivity)
    calc
      _=(2*ℒ^2)*F.n:=by ring
      _≤(r:ℝ)*F.n:=hh
      _=(↑(r*F.n):ℝ):=(Nat.cast_mul r F.n).symm
  obtain ⟨hLarge₁,hLarge₂,hBudget⟩:=hNumbers Q F.k (by exact_mod_cast F.two_le) (by exact_mod_cast hkQ)
  have hLarge₁':4*π*Cb*Real.exp (ρ+5)<(Deg.d:ℝ)^h*Real.log 2:=hLarge₁
  have hLarge₂':32/(1/(4*Cb))*Real.exp (2*ρ+7)+2*(8*Cb*ℓ+8)<2*π*(Deg.d:ℝ)^h:=hLarge₂
  obtain ⟨D,D',hD,DynV⟩:=actual_critical_value_dyn Deg.hd F.n_pos L O.Ueq O.Vconn O.Vbounded O.Vfull O.skip O.zero
  obtain ⟨φ,Θ,hExt⟩:=exterior_pair_exists DynV.isCompact_K DynV.conn.isPreconnected DynV.full DynV.nontriv
  let XExt:Ext (criticalIter Deg.d c '' littleFill L) φ Θ:=⟨hExt⟩
  have hQcov:=frame_cover F G T hS hT 1
  have hAhol:=base_wire_lift_holo G (idx_lt F.n_pos 1) hQcov (hT 1).A_cont (hT 1).A_maps (hT 1).A_eq
  have hLength:∀ J:ℕ,∫ s in (Real.log 2/(Deg.d:ℝ)^J)..Real.log 2,vel (T 1).A s≤ℓ:=hLen F c hc G T hS hT hTau 1
  obtain ⟨W,hW,hVar⟩:=actual_cumulative_arm_metric Deg.hd hAhol (hT 1).A_cont (hT 1).A_maps hℓ0 hLength
  have hInj' := hInj F c hc G T hS hPeriod hF hT hTau 1
  rw [hi] at hInj'
  have hAE:= (hT 1).A_eq
  rw [hi] at hAE
  have hLog:=actual_base_log_variation Deg.hd hc G hp hQcov (hT 1).A_cont (hT 1).A_maps hAE hℓ0 hCb hLength hInj'
  obtain ⟨hPlO,hPlB,hPlC,hKPl⟩:=actual_center_cap_contains_value_fill Deg.hd hc hp G L O.zero Y hVo hVb hBphase (h+r)
  obtain ⟨Δ,hΔ,hΔc,hΔw,hΔdisk,hOther⟩:=hDisks F c hc G hS hw hF
  have hSeed'' : SideSeed Deg.d F.n Deg.hd c G 1 (F.P 1) (T 1).A α β (2*(F.n:ℝ)*ℒ^2) (X*Real.sqrt ℒ):=by simpa only [hi] using hSeed'
  have hCap:∀ P:ℂ→ℂ,Univ (((criticalIter Deg.d c)^[h*F.n])⁻¹' centerMarks Deg.d c)ᶜ P →
      ∀ z∈frontier Pl,∃ b∈Sh (Deg.d^h),Near P ρ z (G.H 1 b):=
    fun P hP=>actual_cap_frontier_localization Deg.hd hc G hp hQcov (hT 1).A_cont (hT 1).A_maps hAE hSeed'' hαβ hβ1 hαL hβL hBphase hOnly hAvoid h r hDepth hP
  obtain ⟨γ,hγ,hMark',hγLen⟩:=actual_center_short_loop_from_base Deg.hd hc (by omega) G hp XExt DynV.nontriv.nonempty
    hQcov (hT 1).A_cont (hT 1).A_maps hAE hℓ0 hCb hρ0 hW hVar hInj' hLog h hLarge₁' hLarge₂'
    hPlO hPlB hPlC hKPl hCap hΔ hΔc hΔw hΔdisk hOther
  exact ⟨φ,Θ,XExt,γ,hγ,hMark',hγLen.trans (ENNReal.ofReal_le_ofReal hBudget)⟩

end GeneralMultibrot.UnboundedNonfixedFrameShortLoop
