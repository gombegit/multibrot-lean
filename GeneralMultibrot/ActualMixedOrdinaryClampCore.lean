/- Genuine mixed-return PLY clamp. Tested points use the literal
normalized current-parent chart, transported into the physical
previous-parent loop cap by its true local coordinate. The other
critical values and marked fill remain those of the older return. -/
module
public import GeneralMultibrot.UnboundedActualVariableClamp
public import GeneralMultibrot.ActualOddPLYTouch
public import GeneralMultibrot.ActualContainPLYWitness
public import GeneralMultibrot.ActualMixedCapMark
public import GeneralMultibrot.ActualCanonicalDividerClosedWake
public import GeneralMultibrot.UnboundedActualOrdinaryExponent
public import GeneralMultibrot.UnboundedMarkedAttachmentOrdinary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.ActualOddPLYTouch GeneralMultibrot.ActualContain
open GeneralMultibrot.ActualOddClampMark GeneralMultibrot.ActualCanonicalDividerClosedWake
open GeneralMultibrot.ActualOrdinaryExponent
open GeneralMultibrot.ActualSibling21
open GeneralMultibrot.UnboundedCanonicalMarkedMatch GeneralMultibrot.UnboundedActualVariableClamp
open GeneralMultibrot.UnboundedQuantitative
open GeneralMultibrot.UnboundedPLYLoopWitness GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualValuePhase GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedPLYActualRays
namespace GeneralMultibrot.ActualMixedOrdinaryClampCore
set_option maxHeartbeats 3100000

theorem actual_mixed_ordinary_clamp_core {d p n m Q:ℕ}(hd:2≤d)(hp:0<p)(hn:0<n)(hm:0<m)(hDiv:p∣n)(hQ:0<Q)
    {e G:ℝ}(he:0<e)(hG:0<G)
    {c:ℂ}(hc:c∈attractingPeriodLocus d (n*m))(AC:HyperbolicMultiplierChart d (n*m) c)
    {FC ΨG:ℂ→ℂ}(hFC:ContinuousOn FC (closedBall 0 1))(hEqC:EqOn FC AC.ψ (ball 0 1))
    (hΨG:AnalyticOnNhd ℂ ΨG (ball 0 (1+e)))(hΨGEq:EqOn ΨG AC.ψ (ball 0 1))
    (hDg:∀w:ℂ,‖w‖≤1+e/2→‖deriv ΨG w‖≤(4*G/e)*‖deriv AC.ψ 0‖)
    {η:ℂ}(hη:‖η‖=1)(hNe:η^(d-1)≠1){a:ℤ}(ha:IsCoprime a (Q:ℤ))
    (hξ:η^(d-1)=exp (2*π*I*(a/Q)))
    {N:Set ℂ}(hN:IsCompact N)(hNC:IsPreconnected N)(hNM:N⊆multibrotSet d)(hrN:FC η∈N)
    {Y W:ℂ→ℂ}(hY:ContinuousOn Y N)(hYP:∀x∈N,ExactPeriodicPoint d x (Y x) (n*m))
    (hYr:cycleMultiplier d (FC η) (Y (FC η)) (n*m)=η^(d-1))
    (hYR:∀x∈N,x≠FC η→1<‖cycleMultiplier d x (Y x) (n*m)‖)
    (hW:ContinuousOn W N)(hWP:∀x∈N,ExactPeriodicPoint d x (W x) p)
    (hWR:∀x∈N,1<‖cycleMultiplier d x (W x) p‖)
    {ℓ ε:ℝ}(hℓ:0≤ℓ)(hε:0<ε)
    (hBudget:(m:ℝ)*(1+ℓ)≤(Q:ℝ)^(1/10:ℝ))
    (hSmall:8*(PLYconstant d+1)*(m:ℝ)*(1+ℓ)/Q<min (1/2:ℝ) (e/(4*(2:ℝ)^((d-1)-1)))/2)
    {J Ψ0 B:ℂ→ℂ}{ζ:ℂ}
    (hJ:ContinuousOn J (closedBall η ((2:ℝ)^((d-1)-1)*(8*(PLYconstant d+1)*(m:ℝ)*(1+ℓ)/Q))))
    (hJC:∀w∈closedBall η ((2:ℝ)^((d-1)-1)*(8*(PLYconstant d+1)*(m:ℝ)*(1+ℓ)/Q)),
        ‖J w-ζ‖≤ε/16∧Ψ0 (J w)=ΨG w)
    (hBc:ContinuousOn B (ball ζ ε))
    (hBP:∀w∈ball ζ ε,ExactPeriodicPoint d (Ψ0 w) (B w) p)
    (hAnchor:B (J η)=W (FC η))
    (hMakeLoop:∀w:ℂ,‖w-ζ‖≤ε/16→Ψ0 w∈multibrotSet d→
      ∀L:LittleReturn d (Ψ0 w) n,L.U=connectedComponentIn (((criticalIter d (Ψ0 w))^[n])⁻¹' L.V) 0→
      IsPreconnected L.V→Bornology.IsBounded L.V→IsPreconnected L.Vᶜ→
      (∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d (Ψ0 w))^[i] z≠0)→
      (0:ℂ)∈littleFill L→B w∈criticalIter d (Ψ0 w) '' littleFill L→
      1<‖deriv ((criticalIter d (Ψ0 w))^[n]) (B w)‖→
      let K:=criticalIter d (Ψ0 w) '' littleFill L
      ∃φ Θ:ℂ→ℂ,Ext K φ Θ∧∃β:ℝ→ℂ,PwSmooth β∧
        MarkedLoop (K∪otherCriticalValues d (Ψ0 w) n)ᶜ φ β∧
        len (K∪otherCriticalValues d (Ψ0 w) n)ᶜ β≤ENNReal.ofReal ℓ)
    (hGeom:∀x∈N,x≠FC η→∃L:LittleReturn d x n,
      L.U=connectedComponentIn (((criticalIter d x)^[n])⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d x)^[i] z≠0)∧
      (0:ℂ)∈littleFill L∧Y x∈criticalIter d x '' littleFill L∧W x∈criticalIter d x '' littleFill L∧
      (∀i:ℕ,0 < i → i < n → (criticalIter d x '' littleFill L)∩
        ((criticalIter d x)^[i] '' (criticalIter d x '' littleFill L))⊆{W x})∧
      ∃θ:ℤ→ℝ,Angles d (n*m) Q a θ∧∀j,θ j∈landingAngles d hd x (Y x)):
    ∀x∈N,∀y∈N,‖x-y‖≤8*(4*G/e*(2:ℝ)^((d-1)-1))*PLYconstant d*‖deriv AC.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=by
  let Lstar:ℝ:=(2:ℝ)^((d-1)-1)
  have hLstar:0<Lstar:=by dsimp [Lstar];positivity
  let R:=min (1/2:ℝ) (e/(4*Lstar))
  let t:=R/2
  have hR:0<R:=lt_min (by norm_num) (by positivity)
  have ht:0<t:=by dsimp[t];positivity
  have hR2:R≤1/2:=min_le_left _ _
  have hRE:Lstar*R≤e/2:=by
    have h:=min_le_right (1/2:ℝ) (e/(4*Lstar));rw [le_div_iff₀ (by positivity)] at h;nlinarith
  let M:ℝ:=4*G/e*Lstar
  have hM:0<M:=by dsimp[M];positivity
  let Cp:=PLYconstant d
  have hCp:0≤Cp:=PLYconstant_nonneg hd
  let ρ:=8*(Cp+1)*(m:ℝ)*(1+ℓ)/Q
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρt:ρ<t:=hSmall
  have hQR:0<(Q:ℝ):=by exact_mod_cast hQ
  let r:=FC η
  let ξ:=η^(d-1)
  have hSub:ball η (e/2)⊆ball (0:ℂ) (1+e):=by
    intro x hx;apply mem_ball_zero_iff.2
    have h:=norm_sub_le (x-η) (-η);rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hη] at h
    linarith [mem_ball_iff_norm.1 hx]
  have hDer:∀x∈ball η (e/2),‖deriv ΨG x‖≤4*G/e*‖deriv AC.ψ 0‖:=by
    intro x hx;apply hDg
    have h:=norm_sub_le (x-η) (-η);rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hη] at h
    linarith [mem_ball_iff_norm.1 hx]
  obtain ⟨v,hv,hvμ,γ,P,Z,hγ0,hγ,hΓ,hP,hP0,hPD,hInv,hPdef,hZ,hZ0,hPow,hZmap⟩:=
    actual_attachment_local_multiplier_chart_with_lift hd hc AC hFC hEqC hη hNe hR hR2 hRE
      (by positivity:0≤4*G/e*‖deriv AC.ψ 0‖) (hΨG.mono hSub) (hΨGEq.mono inter_subset_right) hDer
  have hξN:‖ξ‖=1:=by dsimp[ξ];rw [norm_pow,hη,one_pow]
  have hShift:∃i:ℕ,Y r=orbitPoint d r v i:=by
    obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hv.periodic (hYP r hrN).periodic
      (by rw [hvμ];exact hξN.le) (by rw [hYr];exact hξN.le)
    exact ⟨i,hi.symm⟩
  have hMatch:BranchMatch d (n*m) P Y r:=actual_root_branch_match_shift hγ hγ0 hΓ hInv hShift
  have hYNe:∀x∈N,cycleMultiplier d x (Y x) (n*m)≠1:=by
    intro x hx heq
    by_cases h:x=r
    · subst x;rw [hYr] at heq;exact hNe heq
    · have hh:=hYR x hx h;rw [heq,norm_one] at hh;exact (lt_irrefl _ hh)
  let μ:=fun x=>cycleMultiplier d x (Y x) (n*m)
  let X:=connectedComponentIn {x∈N|‖μ x-ξ‖≤ρ} r
  have hrX:r∈X:=mem_connectedComponentIn ⟨hrN,by dsimp[μ];rw [hYr,show ξ=η^(d-1) from rfl,sub_self,norm_zero];exact hρ.le⟩
  have hXN:X⊆N:=fun x hx=>(connectedComponentIn_subset _ _ hx).1
  have hXρ:∀x∈X,‖μ x-ξ‖≤ρ:=fun x hx=>(connectedComponentIn_subset _ _ hx).2
  have hMap:∀x∈X,μ x∈ball ξ R:=fun x hx=>mem_ball_iff_norm.2 ((hXρ x hx).trans_lt (hρt.trans (by dsimp[t];linarith)))
  have hMuc:ContinuousOn μ X:=(continuous_cycleMultiplier_joint d (n*m)).continuousOn.comp
    (continuousOn_id.prodMk (hY.mono hXN)) (fun _ _=>mem_univ _)
  have hBranch:=branch_identity_on_connected isPreconnected_connectedComponentIn (hY.mono hXN)
    (fun x hx=>hYP x (hXN hx)) (fun x hx=>hYNe x (hXN hx)) isOpen_ball hP hMap hrX hMatch
  have hPC:∀x∈X,P (μ x)=x:=by
    intro x hx
    obtain ⟨γ',_,hγ'0,_,hInv'⟩:=hBranch x hx
    have h:=hInv'.self_of_nhds
    change P (cycleMultiplier d x (γ' x) (n*m))=x at h
    rw [hγ'0] at h;exact h
  let w:=fun x=>Z (μ x)
  have hwCap:∀x∈X,w x∈closedBall η (Lstar*ρ):=by
    intro x hx
    exact mem_closedBall_iff_norm.2 ((normalized_lift_displacement hd hξN hR hR2 hZ hZ0 hPow (μ x) (hMap x hx)).trans
      (mul_le_mul_of_nonneg_left (hXρ x hx) hLstar.le))
  have hJCap:∀x∈X,‖J (w x)-ζ‖≤ε/16:=fun x hx=>(hJC _ (hwCap x hx)).1
  have hJOpen:∀x∈X,J (w x)∈ball ζ ε:=fun x hx=>mem_ball_iff_norm.2 ((hJCap x hx).trans_lt (by linarith))
  have hPhys:∀x∈X,Ψ0 (J (w x))=x:=by
    intro x hx
    rw [(hJC _ (hwCap x hx)).2]
    have h:=hPC x hx
    rw [hPdef] at h
    exact h
  have hwr:w r=η:=by dsimp[w,μ];rw [hYr];exact hZ0
  have hOld:EqOn (B∘J∘w) W X:=continuous_simple_periodic_agreement isPreconnected_connectedComponentIn
    (hBc.comp (hJ.comp (hZ.continuousOn.comp hMuc hMap) hwCap) hJOpen)
    (hW.mono hXN)
    (fun x hx=>by
      have h:=(hBP _ (hJOpen x hx)).periodic.2
      rw [hPhys x hx] at h;exact h)
    (fun x hx=>(hWP x (hXN hx)).periodic.2)
    (fun x hx=>by intro heq;have h:=hWR x (hXN hx);rw [heq,norm_one] at h;exact (lt_irrefl _ h))
    hrX (by change B (J (w r))=W r;rw [hwr];exact hAnchor)
  have hLoops:∀x∈X,x≠r→∃n':ℕ,ActualLoopWitness d hd n' m Q a x (μ x) (ℓ+1):=by
    intro x hx hne
    obtain ⟨L,hLU,hVc,hVb,hVf,hSkip,h0,hYfill,hWfill,hSep,θ,hθ,hLand⟩:=hGeom x (hXN hx) hne
    obtain ⟨j,hj⟩:=hDiv
    have hj0:0<j:=by by_contra! H;rw [Nat.eq_zero_of_le_zero H,mul_zero] at hj;omega
    have hWFix:PeriodicPointOfPeriod d x (W x) n:=⟨hn,by rw [hj];exact (show IsPeriodicPt (criticalIter d x) p (W x) from (hWP x (hXN hx)).periodic.2).mul_const j⟩
    have hWRepN:1<‖cycleMultiplier d x (W x) n‖:=by
      rw [hj,cycleMultiplier_multiple (hWP x (hXN hx)).periodic,norm_pow]
      exact one_lt_pow₀ (hWR x (hXN hx)) hj0.ne'
    have hTouch:=actual_all_phase_touch_of_value_separation hd hn L hLU hVc hVb hVf hSkip h0 hWFix hWRepN hSep
    have hBfill:B (J (w x))∈criticalIter d x '' littleFill L:=by rw [show B (J (w x))=W x from hOld hx];exact hWfill
    have hRepB:1<‖deriv ((criticalIter d x)^[n]) (B (J (w x)))‖:=by rw [deriv_iterate_eq_cycleMultiplier,show B (J (w x))=W x from hOld hx];exact hWRepN
    have hLoopX:=hMakeLoop (J (w x)) (hJCap x hx) (by rw [hPhys x hx];exact hNM (hXN hx))
    let Geo (v:ℂ):Prop:=∀L:LittleReturn d v n,L.U=connectedComponentIn (((criticalIter d v)^[n])⁻¹' L.V) 0→
      IsPreconnected L.V→Bornology.IsBounded L.V→IsPreconnected L.Vᶜ→
      (∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d v)^[i] z≠0)→
      (0:ℂ)∈littleFill L→B (J (w x))∈criticalIter d v '' littleFill L→
      1<‖deriv ((criticalIter d v)^[n]) (B (J (w x)))‖→
      let K:=criticalIter d v '' littleFill L
      ∃φ Θ:ℂ→ℂ,Ext K φ Θ∧∃β:ℝ→ℂ,PwSmooth β∧
        MarkedLoop (K∪otherCriticalValues d v n)ᶜ φ β∧len (K∪otherCriticalValues d v n)ᶜ β≤ENNReal.ofReal ℓ
    have hGeo₀:Geo (Ψ0 (J (w x))):=hLoopX
    have hGeo₁:Geo x:=Eq.mp (congrArg Geo (hPhys x hx)) hGeo₀
    obtain ⟨φ,Θ,hExt,β,hβ,hMark,hLen⟩:=hGeo₁ L hLU hVc hVb hVf hSkip h0 hBfill hRepB
    have hGeo:∃φ Θ:ℂ→ℂ,Ext (criticalIter d x '' littleFill L) φ Θ∧∃β:ℝ→ℂ,PwSmooth β∧
        MarkedLoop (criticalIter d x '' littleFill L∪otherCriticalValues d x n)ᶜ φ β∧
        len (criticalIter d x '' littleFill L∪otherCriticalValues d x n)ᶜ β≤ENNReal.ofReal (ℓ+1):=
      ⟨φ,Θ,hExt,β,hβ,hMark,hLen.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
    have hWit:=actual_loop_witness_of_geometry hd hn hm hQ (show 0<ℓ+1 by linarith) ha
      L hLU hVc hVb hVf hSkip h0 hTouch hGeo hYfill (hYP x (hXN hx)).periodic.2 rfl (hYR x (hXN hx) hne) hθ hLand
    exact ⟨n,hWit⟩
  have hSmall':Cp*(m:ℝ)*(1+(ℓ+1))/Q≤1:=by
    have h1:Cp*(m:ℝ)*(1+(ℓ+1))/Q≤ρ:=by
      dsimp[ρ];apply div_le_div_of_nonneg_right _ hQR.le
      have h2:Cp*(1+(ℓ+1))≤8*(Cp+1)*(1+ℓ):=by nlinarith [mul_nonneg hCp hℓ]
      nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0≤(m:ℝ) by positivity)]
    exact h1.trans (by dsimp[t,R] at hρt;linarith [min_le_left (1/2:ℝ) (e/(4*Lstar))])
  have hMargin:2*Cp*(m:ℝ)*(1+(ℓ+1))/Q<ρ:=by
    dsimp[ρ];apply div_lt_div_of_pos_right _ hQR
    have h1:2*Cp*(1+(ℓ+1))<8*(Cp+1)*(1+ℓ):=by nlinarith [mul_nonneg hCp hℓ]
    nlinarith only [mul_lt_mul_of_pos_right h1 (Nat.cast_pos.2 hm : 0<(m:ℝ))]
  obtain ⟨_,hSize⟩:=actual_canonical_copy_variable_clamp hd hQ hN hNC hrN hξ hY hYr hYP hYNe hMatch
    hρ hρt (norm_nonneg _) hM.le (show 0≤ℓ+1 by linarith)
    (hP.mono (ball_subset_ball (by dsimp[t];linarith)))
    (fun v hv=>(hPD v (closedBall_subset_ball (by dsimp[t];linarith) hv)).trans (by dsimp[M,Lstar];ring_nf;exact le_rfl))
    hSmall' hMargin hLoops
  intro x hx y hy
  refine (hSize x hx y hy).trans ?_
  have hB:(m:ℝ)*(1+(ℓ+1))/Q≤2*(Q:ℝ)^(-(9/10:ℝ)):=by
    calc
      _≤2*((m:ℝ)*(1+ℓ))/Q:=by apply div_le_div_of_nonneg_right _ hQR.le;nlinarith [mul_nonneg (show 0≤(m:ℝ) by positivity) hℓ]
      _≤2*(Q:ℝ)^(1/10:ℝ)/Q:=by gcongr
      _=2*((Q:ℝ)^(1/10:ℝ)/(Q:ℝ)):=by ring
      _=2*((Q:ℝ)^(1/10:ℝ)/(Q:ℝ)^(1:ℝ)):=by rw [Real.rpow_one]
      _=2*(Q:ℝ)^(-(9/10:ℝ)):=by rw [←Real.rpow_sub hQR];norm_num
  calc
    _=4*M*‖deriv AC.ψ 0‖*Cp*((m:ℝ)*(1+(ℓ+1))/Q):=by ring
    _≤4*M*‖deriv AC.ψ 0‖*Cp*(2*(Q:ℝ)^(-(9/10:ℝ))):=mul_le_mul_of_nonneg_left hB (by positivity)
    _=_:=by dsimp[M,Cp,Lstar];ring
end GeneralMultibrot.ActualMixedOrdinaryClampCore
