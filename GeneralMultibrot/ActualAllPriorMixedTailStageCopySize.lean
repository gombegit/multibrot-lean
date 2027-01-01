/- Actual root-near small-prior mixed reduction in a fixed-base
satellite tail. A genuine older period-n physical loop encloses the
new divider of period n*k, so the PLY exponent carries m=k. Both
the complete cap transport and actual older value-fill membership
are checked, not substituted by closed-wake geometry. -/
module
public import GeneralMultibrot.ActualContainAllPriorTailOrdinaryFrameLoop
public import GeneralMultibrot.ActualMixedStagePLYGeometry
public import GeneralMultibrot.ActualMixedOrdinaryClampCore
public import GeneralMultibrot.ActualMixedCapTransport
public import GeneralMultibrot.ActualMixedCapNumbers
public import GeneralMultibrot.ActualConsecutiveSatelliteChainFull
public import GeneralMultibrot.UnboundedActualNormalizedParentTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedActualTailDelay GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualConsecutiveSatelliteChainFull
open GeneralMultibrot.ActualMixedStagePLYGeometry GeneralMultibrot.ActualMixedOrdinaryClampCore
open GeneralMultibrot.ActualMixedCapTransport GeneralMultibrot.ActualMixedCapNumbers
open GeneralMultibrot.ActualMixedCapMark GeneralMultibrot.UnboundedActualNormalizedParentTransfer
open GeneralMultibrot.ActualStageOldMarkBundle GeneralMultibrot.ActualConsecutiveParentComponentCopy
open GeneralMultibrot.ActualSatelliteCenterNarrowMembership
open GeneralMultibrot.UnboundedGlobalCollar GeneralMultibrot.UnboundedA2 GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.ActualContain GeneralMultibrot.ActualOrdinaryExponent GeneralMultibrot.UnboundedQuantitative
open GeneralMultibrot.UnboundedPLYLoopWitness GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.ActualAllPriorMixedTailStageCopySize
set_option maxHeartbeats 3500000
variable [Deg:CuspDegree]

private def rebase {d n:ℕ}{c c':ℂ}(h:c=c')(A:HyperbolicMultiplierChart d n c):HyperbolicMultiplierChart d n c':=h ▸ A
private lemma rebase_eq {d n:ℕ}{c c':ℂ}(h:c=c')(A:HyperbolicMultiplierChart d n c):(rebase h A).ψ=A.ψ:=by subst c';rfl

theorem actual_all_prior_mixed_tail_stage_copy_size {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase)
    {aTarget:ℝ}(haTarget:0<aTarget)(E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C Lmin θ D:ℝ,∃Q₀:ℕ,1≤C∧1≤Lmin∧0<θ∧θ≤1/100∧0<D∧
      (∀{Q n:ℕ}{c:ℂ},pBase<n→Tail Deg.d Q pBase cBase n c→Nonempty (ActualNFProfile C Q n c))∧
      ∀{Q n k ν:ℕ}{c a:ℂ}(hQ:Q₀≤Q)(hQ2:2≤Q)(hk:2≤k)(hkPow:(k:ℝ)≤(Q:ℝ)^θ)
      (ha:IsCoprime (ν:ℤ) (Q:ℤ)){ν':ℤ}(hInv:(Q:ℤ)∣(ν:ℤ)*ν'-1)
      (hL:Lmin≤Real.log (10*(Q:ℝ)))(hTail:Tail Deg.d Q pBase cBase n c)(hNon:pBase<n)
      (F:ActualNFProfile C Q n c)
      (P:Stage Deg.hd E a F.F.nm F.F.k)
      (S:Stage Deg.hd E a (F.F.nm*F.F.k) k)
      (T:Stage Deg.hd E a ((F.F.nm*F.F.k)*k) Q)
      (hPcenter:P.center=c)
      {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d F.F.nm)
      (AP:HyperbolicMultiplierChart Deg.d F.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (F.F.nm*F.F.k) c)
      (FP FC:ℂ→ℂ),ContinuousOn FP (closedBall 0 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn FC (closedBall 0 1)→EqOn FC AC.ψ (ball 0 1)→InjOn FC (closedBall 0 1)→
      FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→AC.ψ 0=c→
      ∀ζ₀ z₀:ℂ,‖ζ₀‖=1→IsPrimitiveRoot (ζ₀^(Deg.d-1)) F.F.k→FC 1=FP ζ₀→
      ExactPeriodicPoint Deg.d (FC 1) z₀ F.F.nm→cycleMultiplier Deg.d (FC 1) z₀ F.F.nm=ζ₀^(Deg.d-1)→
      ∀ (AC1:HyperbolicMultiplierChart Deg.d ((F.F.nm*F.F.k)*k) S.center)
      (FC1:ℂ→ℂ),ContinuousOn FC1 (closedBall 0 1)→EqOn FC1 AC1.ψ (ball 0 1)→
      FC1 1=S.r→T.r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) S.center)→
      ∀ζ:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) k→FC ζ=S.r→
      ∀η:ℂ,‖η‖=1→‖η-1‖≤(Q:ℝ)^(-aTarget)→FC1 η=T.r→
      η^(Deg.d-1)=cycleMultiplier Deg.d T.r T.rootPoint ((F.F.nm*F.F.k)*k)→
      cycleMultiplier Deg.d T.r T.rootPoint ((F.F.nm*F.F.k)*k)=phaseAngle ((ν:ℝ)/Q)→
      η^(Deg.d-1)≠1→
      ∀x∈T.copy,∀y∈T.copy,‖x-y‖≤D*‖deriv AC1.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=by
  let d:=Deg.d
  have hd:2≤d:=Deg.hd
  obtain ⟨eG,G,heG,hG,hGlobal⟩:=actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (actual_uniform_annular_noncriticality hd)
  obtain ⟨e,r,CTr,he,hr,hCTr,hTransfer⟩:=actual_uniform_normalized_parent_transfer hd heG
  let Lstar:ℝ:=(2:ℝ)^((d-1)-1)
  have hLs:0<Lstar:=by dsimp[Lstar];positivity
  let t:=min (1/2:ℝ) (eG/(4*Lstar))/2
  have ht:0<t:=by dsimp[t];positivity
  let Cp:=PLYconstant d
  have hCp:0≤Cp:=PLYconstant_nonneg hd
  let A:=8*(Cp+1)
  have hA:0<A:=by dsimp[A];positivity
  obtain ⟨D₀,t₀,hD₀,ht₀,N₁,hNumbers⟩:=actual_mixed_cap_numbers hA hLs hCTr hr he haTarget ht
  obtain ⟨C,Lmin,b,N₂,hC,hL,hb,hb1,hExist,hLoop⟩:=
    actual_uniform_all_prior_tail_ordinary_frame_loop hD₀ ht₀ haTarget hcBase E hE
  obtain ⟨θ,hθ,hθ1,N₃,hPriorBudget⟩:=actual_mixed_prior_separation_budget hd hb
  let D:=1+8*(4*G/eG*Lstar)*Cp
  have hD:0<D:=by dsimp[D];positivity
  let Q₀:=max N₁ (max N₂ N₃)
  refine ⟨C,Lmin,θ,D,Q₀,hC,hL,hθ,hθ1,hD,hExist,?_⟩
  intro Q n k ν c a hQ hQ2 hk hkPow ha ν' hInv hLL hTail hNon F P S T hPcenter
    cPar hcPar AP AC FP FC hFP hEqP hFC hEqC hInj hRoot hCenter ζ₀ z₀ hζ₀ hPrim₀ hAttach₀ hz₀ hMult₀
    AC1 FC1 hFC1 hEqC1 hFC11 hRootT ζ hζ hPrim hAttach η hη hNear hChild hEta hXi hNe
  let n₀:=F.F.nm*F.F.k
  have hn₀:0<n₀:=Nat.mul_pos F.F.nm_pos (by have:=F.F.two_le;omega)
  have hcA:c∈attractingPeriodLocus d n₀:=actual_center_mem_locus hd (by dsimp[n₀];rw [Nat.mul_comm];exact F.hc)
  have hcA1:S.center∈attractingPeriodLocus d (n₀*k):=actual_center_mem_locus hd S.centerExact
  obtain ⟨ΨG,hΨG,hΨGEq,_,hDg,_,_⟩:=hGlobal (n₀*k) S.center hcA1 AC1
  obtain ⟨ΨP,J,Ylog,hΨP,hΨPEq,hΨPζ,hJ,hYlog,hJ0,hYlog0,hYd,hJData⟩:=
    hTransfer n₀ k hk c S.center hcA hcA1 AC AC1 FC FC1 ΨG hFC hEqC hFC1 hEqC1 hΨG hΨGEq ζ hζ hPrim (hFC11.trans hAttach.symm)
  clear hGlobal hTransfer
  have hQ1:N₁≤Q:=(le_max_left _ _).trans hQ
  have hQ2':N₂≤Q:=((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hQ3:N₃≤Q:=((le_max_right _ _).trans (le_max_right _ _)).trans hQ
  have hd1:1≤((d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤d-1 by omega)
  have hkR:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hmK:0<((d-1:ℕ):ℝ)*(k:ℝ):=mul_pos (zero_lt_one.trans_le hd1) (zero_lt_one.trans_le hkR)
  let δ:=1/(((d-1:ℕ):ℝ)*(k:ℝ))
  have hδ:0<δ:=one_div_pos.mpr hmK
  have hδ1:δ≤1:= (div_le_one hmK).2 (hd1.trans (le_mul_of_one_le_right (zero_le_one.trans hd1) hkR))
  have hδL:Real.log (1/δ)≤b*Real.log (10*(Q:ℝ)):=hPriorBudget Q hQ3 (by omega) k hk hkPow
  have hδζ:δ≤‖ζ-1‖:=normalized_attachment_separation hd hk hζ hPrim
  obtain ⟨ε,ell,hε,hε1,hCap,hell,hMargin,Ψ0,B,hΨ0,hΨ0Eq,hΨ00,hB,hB0,hBP,hMakeLoop⟩:=
    hLoop hQ2' hQ2 hLL hTail hNon F hcPar AP AC FP FC hFP hEqP hFC hEqC hInj hRoot hCenter ζ₀ z₀ hζ₀ hPrim₀ hAttach₀ hz₀ hMult₀ ζ hζ δ hδ hδ1 hδL hδζ
  clear hLoop hPriorBudget
  have hk2:2≤(k:ℝ):=by exact_mod_cast hk
  have hkSq:1≤(k:ℝ)^2:=by nlinarith
  obtain ⟨hLength,hBudget,hMarginε,hMarginT,_⟩:=hMargin k θ hkR hθ.le hθ1 hkPow
  let ρ:=A*(k:ℝ)*(1+ell)/Q
  obtain ⟨hρt,hρr,hρε,hρe⟩:=hNumbers Q hQ1 (by omega) k hkR ell ε hell hε hCap hMarginε hMarginT
  clear hNumbers hMargin
  let bT:ℝ:=(Q:ℝ)^(-aTarget)
  have hbT:0≤bT:=by dsimp[bT];positivity
  obtain ⟨hJClamp,hTransClamp,hJSeg,hTransSeg⟩:=
    actual_mixed_cap_transport hζ hr he hε hCTr hbT (show 0≤Lstar*ρ by positivity) hNear hρr hρε hρe
      hJ.continuousOn
      (fun w hw=>⟨(hJData w hw).1,(hJData w hw).2.1.trans (div_le_self (by positivity) hkSq)⟩)
      hΨP hΨPEq hΨ0 hΨ0Eq
  let A0:=rebase hPcenter.symm AC
  have hA0:A0.ψ=AC.ψ:=rebase_eq hPcenter.symm AC
  have hContact:F.G.H 1 1∈phaseContacts d P.center n₀ 1:=by
    rw [hPcenter];dsimp[n₀];rw [Nat.mul_comm];exact actual_profile_phase_one_contact F
  obtain ⟨Y,W,hY,hYP,hYr,hYRep,hTW,hWa,hW0,hWP,hWR,hGeom⟩:=
    actual_mixed_stage_ply_geometry hd E hE P S T (S.connected hE) (T.connected hE) A0 hContact hXi hInv
  have hW0':W c=F.G.H 1 1:=by rwa [hPcenter] at hW0
  have hPcw:P.center∈P.wake:=by
    obtain ⟨hcP,_⟩:=actual_stage_center_mark hd E hE P
    have hPar:P.r∈parabolicReturnParameters d n₀:=by
      refine ⟨P.rootPoint,⟨P.pos,(show IsPeriodicPt (criticalIter d P.r) F.F.nm P.rootPoint from P.rootExact.periodic.2).mul_const F.F.k⟩,?_⟩
      rw [cycleMultiplier_multiple P.rootExact.periodic,P.rootPrimitive.pow_eq_one]
    rcases (P.copy_in_wake_or_root hcP).2 with h|h
    · exact h
    · have hh:P.center∈hyperbolicLocus d:=⟨n₀,0,P.centerExact.periodic,by rw [P.centerExact.multiplier_zero hd,norm_zero];norm_num⟩
      exact False.elim ((hyperbolic_not_parabolicReturn hd (h ▸ hh)) hPar)
  have hAU:AC.ψ '' ball 0 1⊆P.wake:=by
    have hh:=actual_stage_parent_disk_mem_wake hd E P hPcw A0
    rwa [hA0] at hh
  obtain ⟨hIncS,hWakeS,_,_,_,_⟩:=actual_consecutive_satellite_copies_nested_full hd E hE P S
  have hSroot:S.r∈S.copy:=(S.compact_root hE).2
  have hRootW:FC ζ∈P.wake:=by rw [hAttach];exact hWakeS hSroot
  have hH1:connectedComponentIn (hyperbolicLocus d) S.center⊆S.copy:=
    actual_consecutive_parent_component_inside_copy hd E hE S T (T.connected hE) S.centerExact hRootT
  have hηNe1:η≠1:=fun he=>hNe (by rw [he,one_pow])
  have hΨGclosed:EqOn ΨG FC1 (closedBall 0 1):=chart_boundary_eq
    (hΨG.continuousOn.mono (closedBall_subset_ball (by linarith))) hFC1
    (fun w hw=>(hΨGEq hw).trans (hEqC1 hw).symm)
  have hΨG1:ΨG 1=FC ζ:=by rw [hΨGclosed (by simp),hFC11,hAttach]
  have hΨGη:ΨG η=T.r:=(hΨGclosed (mem_closedBall_zero_iff.2 hη.le)).trans hChild
  have hSeg:MapsTo ΨG (segment ℝ (1:ℂ) η) P.wake:=by
    intro w hw
    rcases actual_unit_segment_cases hη hηNe1 hw with h|h|h
    · rw [h,hΨG1];exact hRootW
    · rw [h,hΨGη];exact hTW (T.compact_root hE).2
    · rw [hΨGEq h];exact hWakeS (hH1 (AC1.ψ_maps h))
  have hSegR:segment ℝ (1:ℂ) η⊆ball (0:ℂ) (1+eG):=
    ((convex_closedBall (0:ℂ) 1).segment_subset (by simp) (mem_closedBall_zero_iff.2 hη.le)).trans (closedBall_subset_ball (by linarith))
  have hAnchor:B (J η)=W T.r:=by
    have hX:=actual_mixed_cap_mark (c:=c) hζ hε hFC hEqC AC.ψ_analytic.continuousOn hB.continuousOn
      hWa.continuousOn hAU hRootW
      (fun u hu=>by rw [←hΨ0Eq hu];exact hBP _ (Or.inl hu)) hWP hWR (by rw [hCenter,hB0,hW0'])
      hJSeg (hΨG.continuousOn.mono hSegR) hJ0 hΨG1
      (fun w hw=>mem_ball_iff_norm.2 ((hTransSeg w hw).1.trans_lt (by linarith))) hSeg
      (fun w hw=>(hTransSeg w hw).2) (fun u hu=>hBP _ (Or.inr hu))
    rwa [hΨGη] at hX
  obtain ⟨hNT,hRT⟩:=T.compact_root hE
  have hNM:T.copy⊆multibrotSet d:=fun x hx=>(T.copy_in_wake_or_root hx).1
  have hYr':cycleMultiplier d (FC1 η) (Y (FC1 η)) (n₀*k)=η^(d-1):=by rw [hChild,hYr,←hEta]
  have hξ:η^(d-1)=exp (2*π*I*((ν:ℤ)/Q)):=by rw [hEta,hXi];unfold phaseAngle;push_cast;congr 1;ring
  have hSize:=actual_mixed_ordinary_clamp_core hd F.F.nm_pos hn₀ (by omega:0<k)
    (by dsimp[n₀];exact dvd_mul_right _ _) (by omega:0<Q)
    heG hG hcA1 AC1 hFC1 hEqC1 hΨG hΨGEq hDg hη hNe ha hξ hNT (T.connected hE).isPreconnected hNM
    (hChild.symm ▸ hRT) hY hYP hYr' (fun x hx hne=>hYRep x hx (by rwa [hChild] at hne))
    (hWa.continuousOn.mono hTW) (fun x hx=>hWP x (hTW hx)) (fun x hx=>hWR x (hTW hx))
    hell hε hBudget hρt hJClamp hTransClamp (hB.continuousOn.mono subset_union_right)
    (fun u hu=>hBP _ (Or.inr hu)) (hChild.symm ▸ hAnchor) hMakeLoop
    (fun x hx hne=>hGeom x hx (by rwa [hChild] at hne))
  intro x hx y hy
  exact (hSize x hx y hy).trans (by
    have hC:8*(4*G/eG*Lstar)*Cp≤D:=by dsimp[D];linarith only
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      (Real.rpow_nonneg (by positivity:(0:ℝ)≤Q) (-(9/10:ℝ))))
end GeneralMultibrot.ActualAllPriorMixedTailStageCopySize
