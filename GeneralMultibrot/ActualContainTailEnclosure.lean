/- Actual same-pair center enclosure along a satellite Tail starting
   at any fixed genuine base center. Proof from our checked center
   enclosure, using its genuine fixed-base side seed instead of a
   main-component Chain. No additional geometric assumptions. -/
module
public import GeneralMultibrot.ActualContainCenterEnclosure
public import GeneralMultibrot.ActualContainChainEnclosure
public import GeneralMultibrot.UnboundedNonfixedTailSideSeed
public import GeneralMultibrot.ActualNFTailProp107Closed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedActualCenterCapPhysical
open GeneralMultibrot.UnboundedActualFrameCharacteristicCap
open GeneralMultibrot.UnboundedActualShortLoopNumbers
open GeneralMultibrot.UnboundedActualFrameArmLength GeneralMultibrot.UnboundedActualBaseWireInj
open GeneralMultibrot.UnboundedActualArmMetric GeneralMultibrot.UnboundedActualBaseLogVariation
open GeneralMultibrot.UnboundedActualCenterShortLoop GeneralMultibrot.UnboundedActualCenterEnclosingLoop GeneralMultibrot.UnboundedActualCapLocalization
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.UnboundedFrameAllPhaseSpacing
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
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.UnboundedActualCenterArmLength GeneralMultibrot.UnboundedActualFrameUndo
open GeneralMultibrot.UnboundedActualBaseWireNet
open GeneralMultibrot.CanonicalFullContinuum (exterior_pair_exists)
open GeneralMultibrot.UnboundedNonfixedChainSideSeed GeneralMultibrot.UnboundedNonfixedLemma111
open GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedActualCenterCapChart GeneralMultibrot.UnboundedActualCapJordanPower
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.UnboundedActualTailDelay GeneralMultibrot.UnboundedNonfixedTailSideSeed
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.ActualContainChainEnclosure
namespace GeneralMultibrot.ActualContainTailEnclosure
set_option maxHeartbeats 3400000
variable [Deg:CuspDegree]

/-- The entire closed cap at the physical depth ceil(4L²) admits
a single simple short loop that avoids each whole excluded physical
spacing disk. In particular every perturbation of the finite marked
orbit within these disks retains the same winding and length bound.
Only the genuine initial pair-length estimate is still input. -/
theorem actual_nonfixed_tail_frame_enclosing_loop_with_curve {C C₁₀:ℝ} (hC:1≤C) (hC₁₀:0<C₁₀)
    {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ Lmin B S:ℝ,1≤Lmin∧1≤B∧1≤S∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→
      (∀i,F.F i=G.H (idx F.n i))→
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ (Q:ℕ),2≤Q→F.k≤Q→Tail Deg.d Q p₀ c₀ F.n c→Lmin≤Real.log (10*(Q:ℝ))→
      InitialLengthNF F G T C₁₀ (Real.log (10*(Q:ℝ)))→
      ∃ α β:ℝ,α<β∧β<α+1∧
        Tendsto (fun t=>physicalStrip Deg.hd c (t,α)) (𝓝[>]0) (𝓝 (G.H 1 1))∧
        Tendsto (fun t=>physicalStrip Deg.hd c (t,β)) (𝓝[>]0) (𝓝 (G.H 1 1))∧
        (phaseAngle α)^(Deg.d^F.n)=phaseAngle α∧(phaseAngle β)^(Deg.d^F.n)=phaseAngle β∧
        (∀θ∈Ioo α β,θ∉landingAngles Deg.d Deg.hd c (G.H 1 1))∧
        orbitPoint Deg.d c 0 1∈connectedComponentIn
          (actualClosedRay Deg.hd c α (G.H 1 1)∪actualClosedRay Deg.hd c β (G.H 1 1))ᶜ
          (physicalStrip Deg.hd c (1,(α+β)/2))∧
        let L:=Real.log (10*(Q:ℝ))
        let l:=⌈4*L^2⌉₊
        let Pl:=connectedComponentIn (((criticalIter Deg.d c)^[l*F.n])⁻¹'
          sectorBelow Deg.hd c α β 1 (G.H 1 1)) (orbitPoint Deg.d c 0 1)
        let D:Fin F.n→Set ℂ:=fun j=>closedBall (orbitPoint Deg.d c 0 j.val)
          (spacing (F.S:Set ℂ) (orbitPoint Deg.d c 0 j.val)/(16*S))
        (∀ j:Fin F.n,D j⊆G.H j.val '' ball 0 (1/2))∧
        G.H 1 '' ball 0 1⊆Pl∧
        IsOpen Pl∧Bornology.IsBounded Pl∧IsConnected Pl∧
        ((criticalIter Deg.d c)^[F.n] (G.H 1 1)=G.H 1 1)∧
        Nonempty (ClosedPowerChart Pl (sectorBelow Deg.hd c α β 1 (G.H 1 1)) ((criticalIter Deg.d c)^[l*F.n]) (orbitPoint Deg.d c 0 1) (Deg.d^l))∧
        (∃ J:ℝ→ℂ,∃ T':Set ℝ,CenterCurve Deg.hd c (l*F.n) α β (G.H 1 1) Pl J T')∧
        ∃ γ:ℝ→ℂ,PwSmooth γ∧γ 0=γ 1∧InjOn γ (Ico 0 1)∧
          (∀ t∈Icc (0:ℝ) 1,γ t∈(closure Pl∪⋃ j:{j:Fin F.n // j.val≠1},D j.1)ᶜ)∧
          (∀ z∈closure Pl,wind γ z=1∨wind γ z= -1)∧
          (∀ j:{j:Fin F.n // j.val≠1},∀z∈D j.1,wind γ z=0)∧
          len (closure Pl∪⋃ j:{j:Fin F.n // j.val≠1},D j.1)ᶜ γ≤ENNReal.ofReal (Real.exp (B*Real.sqrt L)):=by
  obtain ⟨Lmin,X,hLmin,hX,hSeed⟩:=actual_nonfixed_tail_side_seed (Deg:=Deg) hC hC₁₀ hc₀ E hE
  obtain ⟨Cb,hCb,hInj⟩:=actual_frame_base_wire_inj (Deg:=Deg) hC
  obtain ⟨K,hK,hLen⟩:=actual_frame_arm_length (Deg:=Deg) hC
  obtain ⟨A,B,hA,hB,hNumbers⟩:=actual_short_loop_numbers Deg.hd hCb hK hX.le
  obtain ⟨S,hS1,hSpacing⟩:=actual_frame_all_phase_spacing (Deg:=Deg) hC
  let Lmin':=max Lmin ((A+1)^2)
  refine ⟨Lmin',B,S,hLmin.trans (le_max_left _ _),hB,hS1,?_⟩
  intro F c hc G T hS hw hF hCon hPeriod hT hTau Q hQ hkQ hTail hLminQ' hInitial
  have hLminQ:Lmin≤Real.log (10*(Q:ℝ)):=(le_max_left _ _).trans hLminQ' 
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
  have hSeed':=hSeed F c hc G T hS hT hw hF hCon hPeriod hTau Q hQ hTail hLminQ hInitial 1 hi α β hαβ hβ1 hαLand hβLand
    (by simpa only [hi] using hNo) (by simpa only [hi] using hCbase)
  let ℒ:=Real.log (10*(Q:ℝ))
  let ℓ:=K*Real.log (10*(F.k:ℝ))
  let ρ:=X*Real.sqrt ℒ+4
  let h:=⌈A*Real.sqrt ℒ⌉₊
  let l:=⌈4*ℒ^2⌉₊
  let r:=l-h
  let V:=sectorBelow Deg.hd c α β 1 (G.H 1 1)
  let Pl:=connectedComponentIn (((criticalIter Deg.d c)^[l*F.n])⁻¹' V) (orbitPoint Deg.d c 0 1)
  have hℒ:1≤ℒ:=hLmin.trans hLminQ
  have hℓ0:0≤ℓ:=by
    dsimp [ℓ]
    have hkR:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hρ0:0≤ρ:=by dsimp [ρ];positivity
  have hx1:1≤Real.sqrt ℒ:=Real.one_le_sqrt.2 hℒ
  have hx2:(Real.sqrt ℒ)^2=ℒ:=Real.sq_sqrt (by linarith)
  have hAx:A+1≤Real.sqrt ℒ:=by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    exact (le_max_right _ _).trans hLminQ'
  have hhL:(h:ℝ)≤ℒ:=by
    have hh:=(Nat.ceil_lt_add_one (show 0≤A*Real.sqrt ℒ by positivity)).le
    have h1:=mul_le_mul_of_nonneg_right hAx (Real.sqrt_nonneg ℒ)
    nlinarith
  have hL4:4*ℒ^2≤(l:ℝ):=Nat.le_ceil _
  have hhl:h≤l:=by exact_mod_cast (show (h:ℝ)≤l by nlinarith)
  have hl:r+h=l:=Nat.sub_add_cancel hhl
  have hrh:h+r=l:=by omega
  have hr2:2*ℒ^2≤(r:ℝ):=by
    have hh:((r+h:ℕ):ℝ)=(l:ℝ):=congrArg (fun n:ℕ=>(n:ℝ)) hl
    rw [Nat.cast_add] at hh
    nlinarith
  have hDepth:2*(F.n:ℝ)*ℒ^2≤(r*F.n:ℕ):=by
    have hh:=mul_le_mul_of_nonneg_right hr2 (show 0≤(F.n:ℝ) by positivity)
    calc
      _=(2*ℒ^2)*F.n:=by ring
      _≤(r:ℝ)*F.n:=hh
      _=(↑(r*F.n):ℝ):=(Nat.cast_mul r F.n).symm
  obtain ⟨hLarge₁,hLarge₂,hBudget⟩:=hNumbers Q F.k (by exact_mod_cast F.two_le) (by exact_mod_cast hkQ)
  have hLarge₁':4*π*Cb*Real.exp (ρ+5)<(Deg.d:ℝ)^h*Real.log 2:=hLarge₁
  have hLarge₂':32/(1/(4*Cb))*Real.exp (2*ρ+7)+2*(8*Cb*ℓ+8)<2*π*(Deg.d:ℝ)^h:=hLarge₂
  have hQcov:=frame_cover F G T hS hT 1
  have hAhol:=base_wire_lift_holo G (idx_lt F.n_pos 1) hQcov (hT 1).A_cont (hT 1).A_maps (hT 1).A_eq
  have hLength:∀ J:ℕ,∫ s in (Real.log 2/(Deg.d:ℝ)^J)..Real.log 2,vel (T 1).A s≤ℓ:=hLen F c hc G T hS hT hTau 1
  obtain ⟨W,hW,hVar⟩:=actual_cumulative_arm_metric Deg.hd hAhol (hT 1).A_cont (hT 1).A_maps hℓ0 hLength
  have hInj' := hInj F c hc G T hS hPeriod hF hT hTau 1
  rw [hi] at hInj'
  have hAE:= (hT 1).A_eq
  rw [hi] at hAE
  have hLog:=actual_base_log_variation Deg.hd hc G hp hQcov (hT 1).A_cont (hT 1).A_maps hAE hℓ0 hCb hLength hInj'
  let D:Fin F.n→Set ℂ:=fun j=>closedBall (orbitPoint Deg.d c 0 j.val)
      (spacing (F.S:Set ℂ) (orbitPoint Deg.d c 0 j.val)/(16*S))
  have hDisk:∀j:Fin F.n,D j⊆G.H j.val '' ball 0 (1/2):=by
    intro j
    let i:ℤ:=j.val
    have hi:idx F.n i=j.val:=by dsimp [i,idx];rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)];simp
    have he:F.w i=orbitPoint Deg.d c 0 j.val:=by rw [hw,hi]
    have hE:F.F i=G.H j.val:=by rw [hF,hi]
    have hp':0<spacing (F.S:Set ℂ) (F.w i):=spacing_pos F.S.finite_toSet F.n_ntriv _
    have hDi:D j⊆ball (F.w i) (spacing (F.S:Set ℂ) (F.w i)/(8*S)):=by
      change closedBall (orbitPoint Deg.d c 0 j.val) (spacing (F.S:Set ℂ) (orbitPoint Deg.d c 0 j.val)/(16*S))⊆_
      rw [←he]
      apply closedBall_subset_ball
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hp' (show 0<S by linarith)]
    exact hDi.trans (hE ▸ (hSpacing F i).2)
  let Δ:({j:Fin F.n // j.val≠1})→Set ℂ:=fun j=>D j.1
  have hΔ:∀j,IsPreconnected (Δ j):=fun j=>(convex_closedBall _ _).isPreconnected
  have hΔc:∀j,IsClosed (Δ j):=fun j=>isClosed_closedBall
  have hΔw:∀j,orbitPoint Deg.d c 0 j.1.1∈Δ j:=by
    intro j
    exact mem_closedBall_self (div_nonneg (spacing_pos F.S.finite_toSet F.n_ntriv _).le (by positivity))
  have hΔdisk:∀j,Δ j⊆G.H j.1.1 '' ball 0 (1/2):=fun j=>hDisk j.1
  have hPlO:IsOpen Pl:=(hVo.preimage (return_continuous Deg.d c (l*F.n))).connectedComponentIn
  have hPlB:Bornology.IsBounded Pl:=(iterate_preimage_bounded Deg.hd c (l*F.n) hVb).subset (connectedComponentIn_subset _ _)
  obtain ⟨U,hU⟩:=G.chart 1 hp.le
  have hG':G.H 1 '' ball 0 1=fatouComponent Deg.d c (orbitPoint Deg.d c 0 1):=hU.symm ▸ U.bijInner.image_eq
  have hG0:orbitPoint Deg.d c 0 1∈G.H 1 '' ball 0 1:=⟨0,mem_ball_self one_pos,by rw [hU,U.base];rfl⟩
  have hGsub:G.H 1 '' ball 0 1⊆((criticalIter Deg.d c)^[l*F.n])⁻¹' V:=by
    rintro _ ⟨t,ht,rfl⟩
    rw [mem_preimage,actual_phase_power_return Deg.hd hc G hp l (mem_ball1.1 ht).le]
    apply hBphase
    refine ⟨t^(Deg.d^l),mem_ball1.2 ?_,rfl⟩
    rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball1.1 ht) (pow_ne_zero _ (by have :=Deg.hd;omega))
  have hGU:G.H 1 '' ball 0 1⊆Pl:=(show IsPreconnected (G.H 1 '' ball 0 1) from hG'.symm ▸ isPreconnected_connectedComponentIn).subset_connectedComponentIn hG0 hGsub
  have hPlC:IsConnected Pl:=⟨⟨_,hGU hG0⟩,isPreconnected_connectedComponentIn⟩
  have hSeed'' : SideSeed Deg.d F.n Deg.hd c G 1 (F.P 1) (T 1).A α β (2*(F.n:ℝ)*ℒ^2) (X*Real.sqrt ℒ):=by simpa only [hi] using hSeed'
  have hCap:∀ P:ℂ→ℂ,Univ (((criticalIter Deg.d c)^[h*F.n])⁻¹' centerMarks Deg.d c)ᶜ P →
      ∀ z∈frontier Pl,∃ b∈Sh (Deg.d^h),Near P ρ z (G.H 1 b):=
    fun P hP=>by
      have hh:=actual_cap_frontier_localization Deg.hd hc G hp hQcov (hT 1).A_cont (hT 1).A_maps hAE hSeed'' hαβ hβ1 hαL hβL hBphase hOnly hAvoid h r hDepth hP
      simpa only [hrh] using hh
  obtain ⟨γ,hγ,hγClosed,hγSimple,hγOut,hγIn,hγEx,hγLen⟩:=
    actual_center_enclosing_loop_from_base Deg.hd hc (by omega) G hp
      hQcov (hT 1).A_cont (hT 1).A_maps hAE hℓ0 hCb hρ0 hW hVar hInj' hLog h hLarge₁' hLarge₂'
      hPlO hPlB hPlC hCap hΔ hΔc hΔw hΔdisk
  -- The chosen pair has already supplied its exact center-sector
  -- incidence, so build the closed return chart for *this* cap.
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain Deg.hd hc.mem_multibrotSet one_pos hαβ hβ1 hαL hβL
  have hqF:G.H 1 1∈frontier V:=by
    change G.H 1 1∈frontier (_∩{z|greenPotential Deg.d c z<1})
    rw [actual_truncated_sector_frontier_eq Deg.hd hc.mem_multibrotSet one_pos hαβ hβ1 hαL hβL,
      capJordan_eq_three_arcs Deg.hd c (q:=G.H 1 1) one_pos hαβ]
    exact Or.inl (Or.inl ⟨0,by simp,by simp [completedRay,extendLanding]⟩)
  have hqK:G.H 1 1∈filledJuliaSet Deg.d c:=by
    have hCl:closure (phaseFatou Deg.d c 1)⊆filledJuliaSet Deg.d c:=
      closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet Deg.hd c)
    exact hCl hMark.1
  have hCchart:=actual_center_closed_cap_chart Deg.hd hc G hp l hVJ hBphase hOnly hAvoid hqF
  obtain ⟨Cchart⟩:=hCchart
  have hGreen:greenPotential Deg.d c (G.H 1 1)=0:=greenPotential_zero_of_mem_filled Deg.hd hqK
  obtain ⟨J,T',hCurve⟩:=actual_center_curve_from_chart Deg.hd hc.mem_multibrotSet (l*F.n) (Deg.d^l)
    (pow_pos (by have h:=Deg.hd;omega) _) hαβ hβ1 hαL hβL hGreen Cchart
  exact ⟨α,β,hαβ,hβ1,hαL,hβL,hαP,hβP,hNo,hCbase,hDisk,hGU,hPlO,hPlB,hPlC,
    phase_contact_periodic Deg.hd hc hMark,⟨Cchart⟩,⟨J,T',hCurve⟩,γ,hγ,hγClosed,hγSimple,hγOut,hγIn,hγEx,
    hγLen.trans (ENNReal.ofReal_le_ofReal hBudget)⟩


theorem actual_tail_cap_enclosure_with_curve {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C B S Lmin:ℝ,1≤C∧1≤B∧1≤S∧1≤Lmin∧
    (∀{Q p:ℕ}{c:ℂ},p₀<p→Tail Deg.d Q p₀ c₀ p c→Nonempty (ActualNFProfile C Q p c))∧
    ∀{Q p:ℕ}{c:ℂ},2≤Q→Lmin≤Real.log (10*(Q:ℝ))→Tail Deg.d Q p₀ c₀ p c→p₀<p→
      ∀P:ActualNFProfile C Q p c,EnclosureWithCurve P B S:=by
  obtain ⟨C,D,L₀,hC,hD,hL₀,hExist,hInitial⟩:=actual_nonfixed_tail_prop_10_7 hc₀ E hE
  obtain ⟨L₁,B,S,hL₁,hB,hS,hLoop⟩:=actual_nonfixed_tail_frame_enclosing_loop_with_curve hC (show 0<D by linarith) hc₀ E hE
  refine ⟨C,B,S,max L₀ L₁,hC,hB,hS,hL₀.trans (le_max_left _ _),hExist,?_⟩
  intro Q p c hQ hL hTail hNon P
  have hTail':Tail Deg.d Q p₀ c₀ P.F.n c:=P.n_eq.symm ▸ hTail
  exact hLoop P.F c P.hc P.G P.T P.hS P.hw P.hF P.hContact P.hPer P.hT P.hTau Q hQ P.k_le hTail'
    ((le_max_right _ _).trans hL) (hInitial Q hQ ((le_max_left _ _).trans hL) hTail hNon P)


end GeneralMultibrot.ActualContainTailEnclosure
