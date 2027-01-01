/- Genuine general large-prior satellite copy contraction using the physical
large-prior frame loop, actual canonical old/new dividers, and the strict
clamp. The residual inputs are actual nested little-return geometry
and preconnectedness of the parameter survivor copy, not loop/size laws. -/
module
public import GeneralMultibrot.ActualOddClampMark
public import GeneralMultibrot.UnboundedCanonicalClampedCopy
public import GeneralMultibrot.ActualContainAllPriorTailOrdinaryFrameLoop
public import GeneralMultibrot.ActualOddPLYTouch
public import GeneralMultibrot.ActualContainPLYWitness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedActualTailDelay GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualContain GeneralMultibrot.ActualOddClampBudget GeneralMultibrot.ActualOddClampMark
open GeneralMultibrot.UnboundedQuantitative
open GeneralMultibrot.ActualOddPLYTouch GeneralMultibrot.ActualOrdinaryExponent
open GeneralMultibrot.UnboundedGlobalCollar GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedChartCollarGlue
open GeneralMultibrot.ActualSibling21 GeneralMultibrot.ActualCanonicalDividerClosedWake
open GeneralMultibrot.UnboundedCanonicalMarkedMatch GeneralMultibrot.UnboundedCanonicalClampedCopy
open GeneralMultibrot.UnboundedPLYLoopWitness GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualValuePhase GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedPLYActualRays
namespace GeneralMultibrot.ActualAllPriorTailOrdinaryCopyClamp
set_option maxHeartbeats 3500000
variable [Deg:CuspDegree]

theorem actual_all_prior_tail_ordinary_copy_clamp
    {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C Lmin D b:ℝ,∃Q₀:ℕ,1≤C∧1≤Lmin∧0<D∧0<b∧b≤1∧
    (∀{Q n:ℕ}{c:ℂ},p₀<n→Tail Deg.d Q p₀ c₀ n c→Nonempty (ActualNFProfile C Q n c))∧
    ∀{Q n:ℕ}{c:ℂ}(hQ:Q₀≤Q)(hQ2:2≤Q)(hL:Lmin≤Real.log (10*(Q:ℝ)))(hTail:Tail Deg.d Q p₀ c₀ n c)(hNon:p₀<n)
    (F:ActualNFProfile C Q n c)
    {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d F.F.nm)
    (AP:HyperbolicMultiplierChart Deg.d F.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (F.F.nm*F.F.k) c)
    (FP FC:ℂ→ℂ),ContinuousOn FP (closedBall (0:ℂ) 1)→EqOn FP AP.ψ (ball 0 1)→
    ContinuousOn FC (closedBall (0:ℂ) 1)→EqOn FC AC.ψ (ball 0 1)→InjOn FC (closedBall 0 1)→
    FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→AC.ψ 0=c→
    ∀ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) F.F.k→FC 1=FP ζ→
    ExactPeriodicPoint Deg.d (FC 1) z₀ F.F.nm→cycleMultiplier Deg.d (FC 1) z₀ F.F.nm=ζ^(Deg.d-1)→
    ∀η:ℂ,‖η‖=1→∀δ:ℝ,0<δ→δ≤1→Real.log (1/δ)≤b*Real.log (10*(Q:ℝ))→δ≤‖η-1‖→∀a:ℤ,IsCoprime a (Q:ℤ)→
    η^(Deg.d-1)=Complex.exp (2*π*I*(a/Q))→η^(Deg.d-1)≠1→
    ∀N:Set ℂ,IsCompact N→IsPreconnected N→N⊆multibrotSet Deg.d→FC η∈N→
    ∀Y W:ℂ→ℂ,ContinuousOn Y N→(∀x∈N,ExactPeriodicPoint Deg.d x (Y x) (F.F.nm*F.F.k))→
    cycleMultiplier Deg.d (FC η) (Y (FC η)) (F.F.nm*F.F.k)=η^(Deg.d-1)→
    (∀x∈N,x≠FC η→1<‖cycleMultiplier Deg.d x (Y x) (F.F.nm*F.F.k)‖)→
    ContinuousOn W (N∪AC.ψ '' ball 0 1)→W c=F.G.H 1 1→
    (∀x∈N∪AC.ψ '' ball 0 1,ExactPeriodicPoint Deg.d x (W x) F.F.nm)→
    (∀x∈N∪AC.ψ '' ball 0 1,1<‖cycleMultiplier Deg.d x (W x) F.F.nm‖)→
    (∀x∈N,x≠FC η→∃ L:LittleReturn Deg.d x (F.F.nm*F.F.k),
      L.U=connectedComponentIn (((criticalIter Deg.d x)^[F.F.nm*F.F.k])⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀z∈L.U,∀i:ℕ,0 < i → i < F.F.nm*F.F.k→ (criticalIter Deg.d x)^[i] z≠0)∧
      (0:ℂ)∈littleFill L∧Y x∈criticalIter Deg.d x '' littleFill L∧W x∈criticalIter Deg.d x '' littleFill L∧
      (∀i:ℕ,0 < i → i < F.F.nm*F.F.k→ (criticalIter Deg.d x '' littleFill L)∩
        ((criticalIter Deg.d x)^[i] '' (criticalIter Deg.d x '' littleFill L))⊆{W x})∧
      ∃θ:ℤ→ℝ,Angles Deg.d (F.F.nm*F.F.k) Q a θ∧∀j,θ j∈landingAngles Deg.d Deg.hd x (Y x))→
    ∀x∈N,∀y∈N,‖x-y‖≤D*‖deriv AC.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=by
  let d:=Deg.d
  have hd:2≤d:=Deg.hd
  obtain ⟨e,G,he,hG,hGlobal⟩:=actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (UnboundedA2.actual_uniform_annular_noncriticality hd)
  let Lstar:ℝ:=(2:ℝ)^((d-1)-1)
  have hLstar:0<Lstar:=by dsimp [Lstar];positivity
  let R:=min (1/2:ℝ) (e/(4*Lstar))
  let t:=R/2
  have hR:0<R:=lt_min (by norm_num) (by positivity)
  have ht:0<t:=by dsimp [t];positivity
  have hR2:R≤1/2:=min_le_left _ _
  have hRE:Lstar*R≤e/2:=by
    have h:=min_le_right (1/2:ℝ) (e/(4*Lstar));rw [le_div_iff₀ (by positivity)] at h;nlinarith
  let M:ℝ:=4*G/e*Lstar
  have hM:0<M:=by dsimp[M];positivity
  let Cp:=PLYconstant d
  have hCp:0≤Cp:=PLYconstant_nonneg hd
  let Cρ:=8*(Cp+1)
  have hCρ:0<Cρ:=by dsimp[Cρ];positivity
  let D₀:=Cρ*(1+Lstar)
  have hD₀:0<D₀:=by dsimp[D₀];positivity
  let t₀:=min t 1
  have ht₀:0<t₀:=lt_min ht one_pos
  obtain ⟨C,Lmin,b,Q₀,hC,hLm,hb,hb1,hExist,hLoop⟩:=actual_uniform_all_prior_tail_ordinary_frame_loop hD₀ ht₀ one_pos hc₀ E hE
  let D:=1+8*M*Cp
  have hD:0<D:=by dsimp [D];positivity
  refine ⟨C,Lmin,D,b,Q₀,hC,hLm,hD,hb,hb1,hExist,?_⟩
  intro Q n c hQ hQ2 hL hTail hNon F cPar hcPar AP AC FP FC hFP hEqP hFC hEqC hInj hRoot hCenter ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hδL hηδ a ha hXi hNe N hN hNC hNM hrN Y W hY hYP hYr hYRep hW hW0 hWP hWRep hGeom
  let p:=F.F.nm
  let k:=F.F.k
  let n₀:=p*k
  let ξ:=η^(d-1)
  let r:=FC η
  have hn:0<n₀:=Nat.mul_pos F.F.nm_pos (by have:=F.F.two_le;omega)
  have hcC:IsCenter d c n₀:=by dsimp[n₀,p,k];rw [Nat.mul_comm];exact F.hc
  have hcA:c∈attractingPeriodLocus d n₀:=⟨0,hcC,by rw [hcC.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨ε,ell,hε,hε1,_,hell,hMargin,Ψ,B,hΨ,hΨEq,hΨ0,hB,hB0,hBP,hMakeLoop⟩:=
    hLoop hQ hQ2 hL hTail hNon F hcPar AP AC FP FC hFP hEqP hFC hEqC hInj hRoot hCenter ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hδL hηδ
  have hQR:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  obtain ⟨hLength,hLM,hCap,hCut,hDecay⟩:=hMargin 1 0 le_rfl (by norm_num) (by norm_num) (by simp)
  simp only [one_mul,mul_one] at hLM hCap hCut hDecay
  obtain ⟨ΨG,hΨG,hΨGEq,_,hDg,_,_⟩:=hGlobal n₀ c hcA AC
  have hSub:ball η (e/2)⊆ball (0:ℂ) (1+e):=by
    intro x hx;apply mem_ball_zero_iff.2
    have h:=norm_sub_le (x-η) (-η);rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hη] at h
    linarith [mem_ball_iff_norm.1 hx]
  have hDer:∀x∈ball η (e/2),‖deriv ΨG x‖≤4*G/e*‖deriv AC.ψ 0‖:=by
    intro x hx;apply hDg
    have h:=norm_sub_le (x-η) (-η);rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hη] at h
    linarith [mem_ball_iff_norm.1 hx]
  obtain ⟨v,hv,hvμ,γ,P,Z,hγ0,hγ,hΓ,hP,hP0,hPD,hInv,hPdef,hZ,hZ0,hPow,hZmap⟩:=
    actual_attachment_local_multiplier_chart_with_lift hd hcA AC hFC hEqC hη hNe hR hR2 hRE
      (by positivity:0≤4*G/e*‖deriv AC.ψ 0‖) (hΨG.mono hSub) (hΨGEq.mono inter_subset_right) hDer
  have hξN:‖ξ‖=1:=by dsimp[ξ];rw [norm_pow,hη,one_pow]
  have hShift:∃i:ℕ,Y r=orbitPoint d r v i:=by
    obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hv.periodic (hYP r hrN).periodic
      (by rw [hvμ];exact hξN.le) (by rw [hYr];exact hξN.le)
    exact ⟨i,hi.symm⟩
  have hMatch:BranchMatch d n₀ P Y r:=actual_root_branch_match_shift hγ hγ0 hΓ hInv hShift
  have hYNe:∀x∈N,cycleMultiplier d x (Y x) n₀≠1:=by
    intro x hx he
    by_cases h:x=r
    · subst x;rw [hYr] at he;exact hNe he
    · have hh:=hYRep x hx h;rw [he,norm_one] at hh;exact (lt_irrefl _ hh)
  let μ:=fun x=>cycleMultiplier d x (Y x) n₀
  let ρ:ℝ:=Cρ*(1+ell)/Q
  let σ:ℝ:=4*Cp*(1+ell)/Q
  let X:=connectedComponentIn {x∈N|‖μ x-ξ‖≤ρ} r
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hσ:0≤σ:=by dsimp [σ];positivity
  have hσρ:σ<ρ:=by
    dsimp [σ,ρ]
    apply div_lt_div_of_pos_right _ hQR
    apply mul_lt_mul_of_pos_right _ (by positivity)
    dsimp [Cρ];linarith
  have hsCap:Lstar*ρ≤D₀*(1+ell)/Q:=by
    calc
      _=(Cρ*Lstar)*(1+ell)/Q:=by dsimp [ρ];ring
      _≤_:=by dsimp [D₀];gcongr;linarith
  have hCapR:Lstar*ρ<ε/16:=hsCap.trans_lt hCap
  have hsR:ρ≤D₀*(1+ell)/Q:=by dsimp [ρ,D₀];gcongr;nlinarith [mul_nonneg hCρ.le hLstar.le]
  have hρt:ρ<t:=(hsR.trans_lt hCut).trans_le (min_le_left _ _)
  have hSmall:Cp*(1+(ell+1))/Q≤1:=by
    have h1:Cp*(1+(ell+1))/Q≤ρ:=by dsimp [ρ,Cρ];apply div_le_div_of_nonneg_right _ hQR.le;nlinarith [mul_nonneg hCp hell]
    exact h1.trans ((hsR.trans_lt hCut).le.trans (min_le_right _ _))
  have hrX:r∈X:=mem_connectedComponentIn ⟨hrN,by dsimp [μ];rw [hYr,show ξ=η^(d-1) from rfl,sub_self,norm_zero];exact hρ.le⟩
  have hXN:X⊆N:=fun x hx=>(connectedComponentIn_subset _ _ hx).1
  have hXρ:∀x∈X,‖μ x-ξ‖≤ρ:=fun x hx=>(connectedComponentIn_subset _ _ hx).2
  have hMap:∀x∈X,μ x∈ball ξ R:=fun x hx=>mem_ball_iff_norm.2 ((hXρ x hx).trans_lt (hρt.trans (by dsimp [t];linarith)))
  have hMuc:ContinuousOn μ X:=(continuous_cycleMultiplier_joint d n₀).continuousOn.comp (continuousOn_id.prodMk (hY.mono hXN)) (fun _ _=>mem_univ _)
  have hBranch:=branch_identity_on_connected isPreconnected_connectedComponentIn (hY.mono hXN)
    (fun x hx=>hYP x (hXN hx)) (fun x hx=>hYNe x (hXN hx)) isOpen_ball hP hMap hrX hMatch
  have hPC:∀x∈X,P (μ x)=x:=by
    intro x hx
    obtain ⟨γ',_,hγ'0,_,hInv'⟩:=hBranch x hx
    have h:=hInv'.self_of_nhds
    change P (cycleMultiplier d x (γ' x) n₀)=x at h
    rw [hγ'0] at h;exact h
  let w:=fun x=>Z (μ x)
  have hwCap:∀x∈X,‖w x-η‖≤ε/16:=by
    intro x hx
    exact (normalized_lift_displacement hd hξN hR hR2 hZ hZ0 hPow (μ x) (hMap x hx)).trans
      ((mul_le_mul_of_nonneg_left (hXρ x hx) hLstar.le).trans hCapR.le)
  have hwB:∀x∈X,w x∈ball η ε:=fun x hx=>mem_ball_iff_norm.2 ((hwCap x hx).trans_lt (by linarith))
  have hAgreeΨ:=unit_center_disks_extension_agree hη hη (show 0<e/2 by positivity) hε
    (hΨG.mono hSub) (hΨ.mono subset_union_right) (hΨGEq.mono inter_subset_right)
    (fun v hv=>hΨEq hv.2)
  have hPhys:∀x∈X,Ψ (w x)=x:=by
    intro x hx
    have hZG:=hZmap (μ x) (hMap x hx)
    have h:=hAgreeΨ ⟨hZG,hwB x hx⟩
    rw [hPdef] at hPC
    exact h.symm.trans (hPC x hx)
  have hBcenter:B 0=W (AC.ψ 0):=by rw [hCenter,hB0,hW0]
  have hOldAt:B η=W r:=actual_odd_old_mark_at_attachment (c:=c) hη hε hFC hEqC AC.ψ_analytic.continuousOn hB.continuousOn hW hrN
    (fun u hu=>by rw [←hΨEq hu];exact hBP u (Or.inl hu)) hWP
    (fun x hx=>by intro h;have hh:=hWRep x hx;rw [h,norm_one] at hh;exact (lt_irrefl _ hh)) hBcenter
  have hwR:w r=η:=by dsimp [w,μ];rw [hYr];exact hZ0
  have hOldB:EqOn (B∘w) W X:=continuous_simple_periodic_agreement isPreconnected_connectedComponentIn
    ((hB.continuousOn.mono (subset_union_right:ball η ε⊆_)).comp (hZ.continuousOn.comp hMuc hMap) hwB)
    (hW.mono (fun x hx=>Or.inl (hXN hx)))
    (fun x hx=>by
      have h:=(hBP (w x) (Or.inr (hwB x hx))).periodic.2
      rw [hPhys x hx] at h
      exact h)
    (fun x hx=>(hWP x (Or.inl (hXN hx))).periodic.2)
    (fun x hx=>by intro h;have hh:=hWRep x (Or.inl (hXN hx));rw [h,norm_one] at hh;exact (lt_irrefl _ hh)) hrX
    (by change B (w r)=W r;rw [hwR];exact hOldAt)
  have hImprove:∀x∈X,‖μ x-ξ‖≤σ:=by
    intro x hx
    by_cases hne:x=r
    · rw [hne,show μ r=ξ from hYr,sub_self,norm_zero];exact hσ
    obtain ⟨L,hLU,hVc,hVb,hVf,hSkip,hL0,hYfill,hWfill,hSep,θ,hθ,hLand⟩:=hGeom x (hXN hx) hne
    have hWRepN:1<‖cycleMultiplier d x (W x) n₀‖:=by
      dsimp [n₀];rw [cycleMultiplier_multiple (hWP x (Or.inl (hXN hx))).periodic,norm_pow]
      exact one_lt_pow₀ (hWRep x (Or.inl (hXN hx))) (by have:=F.F.two_le;dsimp[k];omega)
    have hWFix:PeriodicPointOfPeriod d x (W x) n₀:=⟨hn,(show IsPeriodicPt (criticalIter d x) p (W x) from (hWP x (Or.inl (hXN hx))).periodic.2).mul_const k⟩
    have hTouch:=actual_all_phase_touch_of_value_separation hd hn L hLU hVc hVb hVf hSkip hL0 hWFix hWRepN hSep
    have hℓ:0<ell+1:=by linarith
    have hBfill:B (w x)∈criticalIter d x '' littleFill L:=by rw [show B (w x)=W x from hOldB hx];exact hWfill
    have hRepB:1<‖deriv ((criticalIter d x)^[n₀]) (B (w x))‖:=by rw [deriv_iterate_eq_cycleMultiplier,show B (w x)=W x from hOldB hx];exact hWRepN
    have hLoopX:=hMakeLoop (w x) (hwCap x hx) (by rw [hPhys x hx];exact hNM (hXN hx))
    -- Substitute the literal parameter equality before applying the
    -- dependent geometric little-return theorem.
    let Geo (v:ℂ):Prop:=∀ L:LittleReturn d v n₀,
      L.U=connectedComponentIn (((criticalIter d v)^[n₀])⁻¹' L.V) 0 →
      IsPreconnected L.V → Bornology.IsBounded L.V → IsPreconnected L.Vᶜ →
      (∀z∈L.U,∀i:ℕ,0 < i → i < n₀ → (criticalIter d v)^[i] z≠0) →
      (0:ℂ)∈littleFill L → B (w x)∈criticalIter d v '' littleFill L →
      1<‖deriv ((criticalIter d v)^[n₀]) (B (w x))‖ →
      let K:=criticalIter d v '' littleFill L
      ∃φ Θ:ℂ→ℂ,Ext K φ Θ∧∃β:ℝ→ℂ,PwSmooth β∧
        MarkedLoop (K∪otherCriticalValues d v n₀)ᶜ φ β∧
        len (K∪otherCriticalValues d v n₀)ᶜ β≤ENNReal.ofReal ell
    have hGeo₀:Geo (Ψ (w x)):=hLoopX
    have hGeo₁:Geo x:=Eq.mp (congrArg Geo (hPhys x hx)) hGeo₀
    obtain ⟨φ,Θ,hExt,β,hβ,hMark,hLen⟩:=hGeo₁ L hLU hVc hVb hVf hSkip hL0 hBfill hRepB
    have hGeo:∃φ Θ:ℂ→ℂ,Ext (criticalIter d x '' littleFill L) φ Θ∧∃β:ℝ→ℂ,PwSmooth β∧
        MarkedLoop (criticalIter d x '' littleFill L∪otherCriticalValues d x n₀)ᶜ φ β∧
        len (criticalIter d x '' littleFill L∪otherCriticalValues d x n₀)ᶜ β≤ENNReal.ofReal (ell+1):=
      ⟨φ,Θ,hExt,β,hβ,hMark,hLen.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
    have hθ':Angles d (n₀*1) Q a θ:=by rw [mul_one];exact hθ
    have hyZ:orbitPoint d x (Y x) (n₀*1)=Y x:=by rw [mul_one];exact (hYP x (hXN hx)).periodic.2
    have hyMu:cycleMultiplier d x (Y x) (n₀*1)=μ x:=by rw [mul_one]
    have hyR:1<‖μ x‖:=hYRep x (hXN hx) hne
    have hWit:=actual_loop_witness_of_geometry hd hn (show 0<(1:ℕ) by decide) (show 0<Q by omega) hℓ ha
      L hLU hVc hVb hVf hSkip hL0 hTouch hGeo hYfill hyZ hyMu hyR hθ' hLand
    have hPly:=hWit.bound
    rw [←hXi] at hPly
    simp only [Nat.cast_one,mul_one] at hPly
    have hNonneg:0≤Cp*(1+(ell+1))/Q:=by positivity
    have hI:=exp_displacement_le hNonneg hSmall hPly
    change ‖μ x-ξ‖≤σ
    exact hI.trans (by
      calc
        _=(2*Cp*(ell+2))/Q:=by ring
        _≤σ:=by dsimp [σ];apply div_le_div_of_nonneg_right _ hQR.le;nlinarith [mul_nonneg hCp hell])
  let u:ℂ→ℝ:=fun x=>‖μ x-ξ‖
  have hu:ContinuousOn u N:=((continuous_cycleMultiplier_joint d n₀).continuousOn.comp
    (continuousOn_id.prodMk hY) (fun _ _=>mem_univ _)|>.sub continuousOn_const).norm
  have hu0:u r=0:=by dsimp [u,μ,ξ];rw [hYr,sub_self,norm_zero]
  have hNo:∀x∈X,u x≠ρ:=fun x hx=>(hImprove x hx |>.trans_lt hσρ).ne
  obtain ⟨_,hEqX⟩:=WholeCopy.lt_of_component hN hNC hu hrN (by rw [hu0];exact hρ.le) hNo
  have hNX:N⊆X:=by intro x hx;change x∈connectedComponentIn {c∈N|u c≤ρ} r;rw [hEqX];exact hx
  have hσt:σ<t:=hσρ.trans hρt
  have hSizeσ:σ≤4*Cp*(Q:ℝ)^(-(9/10:ℝ)):=by
    dsimp [σ]
    have hq: (1+ell)/Q≤(Q:ℝ)^(-(9/10:ℝ)):=by
      calc _≤(Q:ℝ)^(1/10:ℝ)/Q:=div_le_div_of_nonneg_right hLM hQR.le
        _=(Q:ℝ)^(1/10:ℝ)/(Q:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
        _=(Q:ℝ)^(-(9/10:ℝ)):=by rw [←Real.rpow_sub hQR];norm_num
    calc 4*Cp*(1+ell)/Q=(4*Cp)*((1+ell)/Q):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hq (by positivity)
  intro x hx y hy
  have hmX:μ x∈closedBall ξ σ:=mem_closedBall_iff_norm.2 (hImprove x (hNX hx))
  have hmY:μ y∈closedBall ξ σ:=mem_closedBall_iff_norm.2 (hImprove y (hNX hy))
  have hXY:‖P (μ x)-P (μ y)‖≤(M*‖deriv AC.ψ 0‖)*‖μ x-μ y‖:=
    (convex_closedBall ξ σ).norm_image_sub_le_of_norm_deriv_le
      (fun v hv=>(hP v (closedBall_subset_ball (hσt.trans (by dsimp[t];linarith)) hv)).differentiableAt)
      (fun v hv=>(hPD v (closedBall_subset_ball (hσt.trans (by dsimp[t];linarith)) hv)).trans
        (by dsimp [M,Lstar];ring_nf;exact le_rfl)) hmY hmX
  rw [hPC x (hNX hx),hPC y (hNX hy)] at hXY
  have hDiff:‖μ x-μ y‖≤2*σ:=by
    have hh:=norm_sub_le (μ x-ξ) (μ y-ξ)
    rw [show μ x-ξ-(μ y-ξ)=μ x-μ y by ring] at hh
    linarith [mem_closedBall_iff_norm.1 hmX,mem_closedBall_iff_norm.1 hmY]
  calc
    ‖x-y‖≤M*‖deriv AC.ψ 0‖*‖μ x-μ y‖:=hXY
    _≤M*‖deriv AC.ψ 0‖*(2*σ):=mul_le_mul_of_nonneg_left hDiff (by positivity)
    _≤M*‖deriv AC.ψ 0‖*(2*(4*Cp*(Q:ℝ)^(-(9/10:ℝ)))):=by gcongr
    _≤D*‖deriv AC.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=by dsimp[D];nlinarith [mul_nonneg (norm_nonneg (deriv AC.ψ 0)) (Real.rpow_nonneg hQR.le (-(9/10:ℝ)))]
end GeneralMultibrot.ActualAllPriorTailOrdinaryCopyClamp
