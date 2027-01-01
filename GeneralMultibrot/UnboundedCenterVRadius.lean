/- Genuine degree-d center scale: the removable critical-return
quotient V_H(ζ)=P_{d,n}(ψ(ζ))/ζ at a center differs from the actual
critical phase conformal radius by the fixed degree factor
d^(−1/(d−1)). Proof via exact multiplier and power return. -/
module
public import GeneralMultibrot.CenterInternalFixedMarks
public import GeneralMultibrot.MultiplierChartGlobal
public import GeneralMultibrot.ProperExterior
public import Mathlib.Analysis.Calculus.DSlope
@[expose] public section
noncomputable section
open Filter Set Topology Metric Function Complex
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterInternalFixedMarks
namespace GeneralMultibrot.UnboundedCenterVRadius
set_option maxHeartbeats 3000000

noncomputable def V (d n:ℕ) (ψ:ℂ→ℂ):ℂ→ℂ:=dslope (fun ζ:ℂ=>criticalOrbit d (ψ ζ) n) 0

lemma dslope_zero_factor {f:ℂ→ℂ} (hf:f 0=0) (w:ℂ):w*dslope f 0 w=f w:=by
  simpa [hf,smul_eq_mul] using sub_smul_dslope f 0 w

lemma V_of_ne {d n:ℕ} {ψ:ℂ→ℂ} (hc:IsCenter d (ψ 0) n) {w:ℂ} (hw:w≠0):
    V d n ψ w=criticalOrbit d (ψ w) n/w:=by
  have h0:criticalOrbit d (ψ 0) n=0:=hc.periodic.2
  rw [V,dslope_of_ne _ hw,slope_def_field,h0,sub_zero,sub_zero]

lemma V_analytic {d n:ℕ} {ψ:ℂ→ℂ} {S:Set ℂ} (hψ:AnalyticOnNhd ℂ ψ S):
    AnalyticOnNhd ℂ (V d n ψ) S:=by
  apply AnalyticOnNhd.dslope
  intro w hw
  exact (analyticAt_criticalOrbit d n (ψ w)).comp (hψ w hw)

lemma cycleMultiplier_first {d n:ℕ} (hn:0<n) (c z:ℂ):
    cycleMultiplier d c z n=(d:ℂ)*z^(d-1)*cycleMultiplier d c (criticalIter d c z) (n-1):=by
  have hN:n-1+1=n:=by omega
  have hF:HasDerivAt (criticalIter d c)^[n]
      (cycleMultiplier d c (criticalIter d c z) (n-1)*((d:ℂ)*z^(d-1))) z:=by
    rw [←hN,Function.iterate_succ]
    exact (hasDerivAt_orbitPoint d c (criticalIter d c z) (n-1)).comp z (hasDerivAt_criticalIter d c z)
  exact ((hasDerivAt_orbitPoint d c z n).unique hF).trans (mul_comm _ _)

lemma center_lead_phase_radius {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c):
    let A:=cycleMultiplier d c c (n-1)
    A*(deriv (G.H 0) 0)^(d-1)=1:=by
  dsimp only
  let H:=G.H 0
  let F:ℂ→ℂ:=(criticalIter d c)^[n-1]
  obtain ⟨C,hC⟩:=G.chart 0 (Nat.zero_le n)
  have hH0:H 0=0:=by dsimp [H];rw [hC,C.base];simp
  have hHol:DifferentiableOn ℂ H (ball 0 1):=by simpa only [H,hC] using C.holo
  have hHd:DifferentiableAt ℂ H 0:=hHol.differentiableAt (ball_mem_nhds _ one_pos)
  have hHder:deriv H 0≠0:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hHol
    (by simpa only [H,hC] using C.bijInner.injOn) (mem_ball_self one_pos)
  have hFc:F c=0:=by
    have hn:n-1+1=n:=by have:=hc.1;omega
    have hh:((criticalIter d c)^[n]) 0=F c:=by rw [←hn,Function.iterate_succ_apply];simp [F,criticalIter,zero_pow (by omega:d≠0)]
    rw [←hh];exact hc.periodic.2
  have hFd:DifferentiableAt ℂ F c:=(differentiable_iterate d c (n-1)).differentiableAt
  let L:=dslope H 0
  let J:=dslope F c
  have hLc:ContinuousAt L (0:ℂ):=continuousAt_dslope_same.2 hHd
  have hJc:ContinuousAt J c:=continuousAt_dslope_same.2 hFd
  have hFJ:∀ w:ℂ,H w^d*J (c+H w^d)=F (c+H w^d):=by
    intro w
    simpa [J,hFc,smul_eq_mul,add_sub_cancel_left] using sub_smul_dslope F c (c+H w^d)
  have hL:∀ w:ℂ,w*L w=H w:=dslope_zero_factor hH0
  have hE:(fun w:ℂ=>J (c+H w^d)*(L w)^d)=ᶠ[𝓝[≠](0:ℂ)] (fun w:ℂ=>L (w^d)):=by
    filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ w:ℂ in 𝓝 (0:ℂ),w∈ball (0:ℂ) 1 from ball_mem_nhds _ one_pos).filter_mono nhdsWithin_le_nhds] with w hw hwb
    have hw0:w≠0:=hw
    have hN:n-1+1=n:=by have:=hc.1;omega
    have hRet:F (c+H w^d)=H (w^d):=by
      have hh:=actual_marked_phase_return hc.1 G 0 hc.1 w (ball_subset_closedBall hwb)
      change ((criticalIter d c)^[n]) (H w)=H (w^d) at hh
      rw [←hN,Function.iterate_succ_apply] at hh
      simpa [F,criticalIter,add_comm] using hh
    have h1:w^d*(J (c+H w^d)*(L w)^d)=w^d*L (w^d):=by
      calc
        _=(w*L w)^d*J (c+H w^d):=by rw [mul_pow];ring
        _=F (c+H w^d):=by rw [hL,hFJ]
        _=H (w^d):=hRet
        _=_:=(hL _).symm
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) h1
  have hJlim:Tendsto (fun w:ℂ=>J (c+H w^d)) (𝓝 (0:ℂ)) (𝓝 (J c)):=by
    have hh:Tendsto (fun w:ℂ=>c+H w^d) (𝓝 (0:ℂ)) (𝓝 c):=by
      simpa [hH0,zero_pow (by omega:d≠0)] using
        ((tendsto_const_nhds : Tendsto (fun _:ℂ=>c) (𝓝 (0:ℂ)) (𝓝 c)).add (hHd.continuousAt.tendsto.pow d))
    exact hJc.tendsto.comp hh
  have hLpow:Tendsto (fun w:ℂ=>L (w^d)) (𝓝 (0:ℂ)) (𝓝 (L 0)):=by
    have hPow:Tendsto (fun w:ℂ=>w^d) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)):=by
      simpa [zero_pow (by omega:d≠0)] using (tendsto_id : Tendsto (fun w:ℂ=>w) (𝓝 (0:ℂ)) (𝓝 (0:ℂ))).pow d
    exact hLc.tendsto.comp hPow
  have e:J c*(L 0)^d=L 0:=tendsto_nhds_unique
    ((((hJlim.mul (hLc.tendsto.pow d)).mono_left nhdsWithin_le_nhds)).congr' hE)
    (hLpow.mono_left nhdsWithin_le_nhds)
  have e2:deriv F c*(deriv H 0)^(d-1)=1:=by
    dsimp [J,L] at e
    simp only [dslope_same] at e
    apply mul_right_cancel₀ hHder
    calc
      _=deriv F c*(deriv H 0)^(d-1+1):=by rw [pow_succ];ring
      _=deriv F c*(deriv H 0)^d:=by rw [show d-1+1=d by omega]
      _=deriv H 0:=e
      _=_:=by simp
  rw [←deriv_iterate_eq_cycleMultiplier]
  exact e2

/-- Exact norm power identity at the true center, no moving-component
continuity or new analytic derivative hypothesis. -/
theorem actual_center_V_radius_power {d n:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈attractingPeriodLocus d n) (A:HyperbolicMultiplierChart d n c)
    (G:MarkedPhaseFamily d n A.center):
    (d:ℝ)*‖V d n A.ψ 0‖^(d-1)=‖deriv (G.H 0) 0‖^(d-1):=by
  have hcenter:=A.center_exact
  have hψ0:A.ψ 0=A.center:=A.ψ_zero
  obtain ⟨u,hu0,huA,huFix⟩:=exists_analytic_periodic_branch hcenter.periodic.2
    (by rw [hcenter.multiplier_zero hd];exact zero_ne_one)
  let v:ℂ→ℂ:=fun ζ=>u (A.ψ ζ)
  have hψA:AnalyticAt ℂ A.ψ 0:=A.ψ_analytic _ (mem_ball_self one_pos)
  have hv0:v 0=0:=by dsimp [v];rwa [hψ0]
  have hvA:AnalyticAt ℂ v 0:=by
    apply AnalyticAt.comp
    · rw [hψ0];exact huA
    · exact hψA
  have hψd:=hψA.differentiableAt.hasDerivAt
  have hvd:=hvA.differentiableAt.hasDerivAt
  have huDer:=huA.differentiableAt.hasDerivAt
  have hf0:cycleMultiplier d A.center (u A.center) n=0:=by rw [hu0,hcenter.multiplier_zero hd]
  have huD:deriv u A.center=parameterSlope d A.center 0 n:=by
    have hh:=(hasDerivAt_moving_orbitPoint d n huDer).unique (huDer.congr_of_eventuallyEq huFix)
    simpa [hu0,hcenter.multiplier_zero hd] using hh.symm
  have hvD:deriv v 0=deriv (fun ζ:ℂ=>criticalOrbit d (A.ψ ζ) n) 0:=by
    have hvCalc:HasDerivAt v ((deriv u A.center)*(deriv A.ψ 0)) 0:=by
      have hD:HasDerivAt u (deriv u A.center) (A.ψ 0):=by rwa [hψ0]
      exact hD.comp 0 hψd
    have hCrit:HasDerivAt (fun ζ:ℂ=>criticalOrbit d (A.ψ ζ) n)
        (parameterSlope d A.center 0 n*deriv A.ψ 0) 0:=by
      have hh:HasDerivAt (fun c:ℂ=>criticalOrbit d c n) (parameterSlope d A.center 0 n) (A.ψ 0):=by
        rw [hψ0]
        exact hasDerivAt_parameterOrbit d A.center 0 n
      exact hh.comp 0 hψd
    rw [hvCalc.deriv,huD,hCrit.deriv]
  let Q:ℂ→ℂ:=fun ζ=>cycleMultiplier d (A.ψ ζ) (criticalIter d (A.ψ ζ) (v ζ)) (n-1)
  have hQ0:Q 0=cycleMultiplier d A.center A.center (n-1):=by dsimp [Q];simp [hψ0,hv0,criticalIter,zero_pow (by omega:d≠0)]
  have hQ:ContinuousAt Q 0:=by
    have ht:ContinuousAt (fun ζ:ℂ=>orbitPoint d (A.ψ ζ) (v ζ) 1) 0:=
      (continuous_orbitPoint_joint d 1).continuousAt.comp (hψA.continuousAt.prodMk hvA.continuousAt)
    have hh:ContinuousAt (fun ζ:ℂ=>cycleMultiplier d (A.ψ ζ) (orbitPoint d (A.ψ ζ) (v ζ) 1) (n-1)) 0:=
      (continuous_cycleMultiplier_joint d (n-1)).continuousAt.comp (hψA.continuousAt.prodMk ht)
    exact hh
  have hMul:∀ᶠ ζ in 𝓝 (0:ℂ),cycleMultiplier d (A.ψ ζ) (v ζ) n=ζ^(d-1):=by
    have hFix:∀ᶠ ζ in 𝓝 (0:ℂ),orbitPoint d (A.ψ ζ) (v ζ) n=v ζ:=
      (show Tendsto A.ψ (𝓝 (0:ℂ)) (𝓝 A.center) by rw [←hψ0];exact hψA.continuousAt.tendsto).eventually huFix
    have hAμ:ContinuousAt (fun ζ:ℂ=>cycleMultiplier d (A.ψ ζ) (v ζ) n) 0:=
      (continuous_cycleMultiplier_joint d n).continuousAt.comp (hψA.continuousAt.prodMk hvA.continuousAt)
    have hm0:cycleMultiplier d (A.ψ 0) (v 0) n=0:=by rw [hψ0,hv0,hcenter.multiplier_zero hd]
    have hSmall:∀ᶠ ζ in 𝓝 (0:ℂ),‖cycleMultiplier d (A.ψ ζ) (v ζ) n‖<1:=by
      have hh:∀ᶠ a:ℂ in 𝓝 (cycleMultiplier d (A.ψ 0) (v 0) n),‖a‖<1:=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by change ‖cycleMultiplier d (A.ψ 0) (v 0) n‖<1;rw [hm0,norm_zero];norm_num)
      exact hAμ.tendsto.eventually hh
    obtain ⟨z,hz,hm⟩:=hc
    have hH:c∈hyperbolicLocus d:=⟨n,z,hz.periodic,hm⟩
    have hPer:=attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hH) ⟨z,hz,hm⟩
    filter_upwards [hFix,hSmall,ball_mem_nhds (0:ℂ) one_pos] with ζ hfix hsmall hζ
    rw [←attractingMultiplier_eq_of_attracting hd (hPer (A.ψ_maps hζ)) ⟨hcenter.1,hfix⟩ hsmall,A.normalize ζ hζ]
  let S:=dslope v 0
  have hSc:ContinuousAt S (0:ℂ):=continuousAt_dslope_same.2 hvA.differentiableAt
  have hE:(fun ζ:ℂ=>(d:ℂ)*Q ζ*(S ζ)^(d-1))=ᶠ[𝓝[≠](0:ℂ)] (fun _:ℂ=>(1:ℂ)):=by
    filter_upwards [hMul.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ζ hζ hne
    have hh:=cycleMultiplier_first (d:=d) hcenter.1 (A.ψ ζ) (v ζ)
    rw [hζ] at hh
    change ζ^(d-1)=(d:ℂ)*(v ζ)^(d-1)*Q ζ at hh
    have hVS:v ζ=ζ*S ζ:=(dslope_zero_factor hv0 ζ).symm
    have hh':ζ^(d-1)=(d:ℂ)*(ζ^(d-1)*S ζ^(d-1))*Q ζ:=by
      calc
        _=(d:ℂ)*(v ζ)^(d-1)*Q ζ:=hh
        _=_:=by rw [hVS,mul_pow]
    apply mul_left_cancel₀ (pow_ne_zero (d-1) (show ζ≠0 from hne))
    calc
      _=(d:ℂ)*(ζ^(d-1)*S ζ^(d-1))*Q ζ:=by ring
      _=ζ^(d-1):=hh'.symm
      _=_:=by ring
  have hProd:Tendsto (fun ζ:ℂ=>(d:ℂ)*Q ζ*(S ζ)^(d-1)) (𝓝 (0:ℂ)) (𝓝 ((d:ℂ)*Q 0*(S 0)^(d-1))):=
    ((tendsto_const_nhds.mul hQ.tendsto).mul (hSc.tendsto.pow (d-1)))
  have e:(d:ℂ)*Q 0*(S 0)^(d-1)=1:=tendsto_nhds_unique
    ((hProd.mono_left nhdsWithin_le_nhds).congr' hE) tendsto_const_nhds
  have hA:=center_lead_phase_radius hd hcenter G
  have heV:S 0=V d n A.ψ 0:=by simpa [S,V] using hvD
  rw [hQ0,heV] at e
  have eN:=congrArg norm e
  have hAN:=congrArg norm hA
  simp only [norm_mul,norm_pow,norm_one,Complex.norm_natCast] at eN hAN
  have hq:0<‖cycleMultiplier d A.center A.center (n-1)‖:=by
    by_contra! h
    have he:‖cycleMultiplier d A.center A.center (n-1)‖=0:=le_antisymm h (norm_nonneg _)
    rw [he,zero_mul] at hAN
    norm_num at hAN
  exact mul_left_cancel₀ hq.ne' (by calc
    _=(d:ℝ)*‖cycleMultiplier d A.center A.center (n-1)‖*‖V d n A.ψ 0‖^(d-1):=by ring
    _=1:=eN
    _=_:=hAN.symm)

end GeneralMultibrot.UnboundedCenterVRadius
