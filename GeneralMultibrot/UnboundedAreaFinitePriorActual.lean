/- Complete finite-small-prior uniform actual MarkLog, with no
dependency on the absolute parent or child period. The finite-k
restriction is used only in the calibrated area continuation collar. -/
module
public import GeneralMultibrot.UnboundedAreaInteriorCalibrated
public import GeneralMultibrot.UnboundedAreaFinitePriorCollar
public import GeneralMultibrot.UnboundedAreaOldMultiplierLower
public import GeneralMultibrot.UnboundedAreaExtendedLog
public import GeneralMultibrot.UnboundedActualNormalizedParentTransfer
public import GeneralMultibrot.UnboundedActualL41
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedGlobalCollar GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedMovingMarkedLog GeneralMultibrot.UnboundedMovingCoroot
open GeneralMultibrot.UnboundedActualNormalizedParentTransfer GeneralMultibrot.UnboundedActualParentCapMark
open GeneralMultibrot.UnboundedAreaInteriorCalibrated GeneralMultibrot.UnboundedAreaFinitePriorCollar
open GeneralMultibrot.UnboundedAreaOldMultiplierLower GeneralMultibrot.UnboundedAreaBetaDefect
open GeneralMultibrot.UnboundedAreaMultiplierSpeed GeneralMultibrot.UnboundedAreaExtendedLog
open GeneralMultibrot.UnboundedActualL41 GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.UnboundedAreaFinitePriorActual
set_option maxHeartbeats 3500000
variable [Deg:CuspDegree]

theorem actual_uniform_finite_prior_mark_log (K:ℕ)(hK:2≤K)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ e C D:ℝ,0<e∧1≤C∧0<D∧
    ∀ p k:ℕ,2≤k→k≤K→∀ cPar c:ℂ,
      cPar∈attractingPeriodLocus Deg.d p→IsCenter Deg.d c (p*k)→
      ∀(AP:HyperbolicMultiplierChart Deg.d p cPar)(AC:HyperbolicMultiplierChart Deg.d (p*k) c)
        (FP F:ℂ→ℂ),
      ContinuousOn FP (closedBall 0 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn F (closedBall 0 1)→EqOn F AC.ψ (ball 0 1)→InjOn F (closedBall 0 1)→
      F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      ∀ζ b:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) k→F 1=FP ζ→
      ExactPeriodicPoint Deg.d (F 1) b p→cycleMultiplier Deg.d (F 1) b p=ζ^(Deg.d-1)→
      ∃ Ψ Z B:ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball 0 (1+e))∧EqOn Ψ AC.ψ (ball 0 1)∧Ψ 1=F 1∧B 1=b∧
      (∀ w∈ball (0:ℂ) (1+e),‖Ψ w-AC.ψ 0‖≤D*‖deriv AC.ψ 0‖)∧
      (∀ w:ℂ,‖w‖≤1+e/2→‖deriv Ψ w‖≤(4*D/e)*‖deriv AC.ψ 0‖)∧
      (∀ w∈ball (0:ℂ) (1+e),deriv Ψ w=0→w^(Deg.d-1)=1 ∧ deriv (deriv Ψ) w≠0)∧
      MarkLog Deg.d p k e C ζ Ψ Z B:=by
  let d:=Deg.d
  have hd:2≤d:=Deg.hd
  obtain ⟨eG,D,heG,hD,hGlobal⟩:=actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd
    (actual_uniform_annular_noncriticality hd)
  obtain ⟨eL,DL,σ,heL,hDL,hσ,hσe,hL41⟩:=actual_uniform_l41 hd
  let eF:=min 1 (min eG (min eL (σ/4)))
  have heF:0<eF:=by dsimp[eF];positivity
  have heF1:eF≤1:=min_le_left _ _
  have heFG:eF≤eG:=(min_le_right _ _).trans (min_le_left _ _)
  have heFL:eF≤eL:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heFσ:eF≤σ/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨eP,r₀,D₀,heP,hr₀,hD₀,hTransfer⟩:=actual_uniform_normalized_parent_transfer hd heF
  obtain ⟨δ,hδ,hCap⟩:=uniform_actual_parent_cap_mark hd heP
  let r:=min (1/2:ℝ) (min r₀ (δ/(2*D₀)))
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r≤1/2:=min_le_left _ _
  have hrr:r≤r₀:=(min_le_right _ _).trans (min_le_left _ _)
  have hrδ:r≤δ/(2*D₀):=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε,ρ,hε,hε1,hρ,hρe,hLow⟩:=actual_uniform_old_multiplier_lower hd heF heF1
  let Cβ:=betaBound d
  have hCβ:1≤Cβ:=by
    let H:ℝ:=(d:ℝ)*((d:ℝ)-1)^2/2
    have hH:0≤H:=by dsimp[H];positivity
    have hdR:2≤(d:ℝ):=by exact_mod_cast hd
    change 1≤4*(d:ℝ)*(1+H)
    nlinarith [mul_nonneg (show 0≤(d:ℝ) by positivity) hH]
  obtain ⟨τ,hτ,hτe,hCollar⟩:=finite_prior_collar_from_area K hK heF hε hε1 hρ hρe hCβ
  let e:=τ/2
  have he:0<e:=by dsimp[e];positivity
  let C:=1+((1+τ+(1+τ/2))/(1+τ-(1+τ/2)))*(2*Real.log Cβ+1-(K:ℝ)^2*Real.log ε)+1-(K:ℝ)^2*Real.log ε
  have hC:1≤C:=by
    dsimp[C]
    have hL:0≤Real.log Cβ:=Real.log_nonneg hCβ
    have hεL:Real.log ε<0:=Real.log_neg hε hε1
    have hX:0≤ -(K:ℝ)^2*Real.log ε:=mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (sq_nonneg _)) hεL.le
    have hDiv:0≤(1+τ+(1+τ/2))/(1+τ-(1+τ/2)):=div_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hDiv (show 0≤2*Real.log Cβ+1-(K:ℝ)^2*Real.log ε by linarith)]
  refine ⟨e,C,D,he,hC,hD,?_⟩
  intro p k hk hkK cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hRoot ζ b hζ hPrim hAttach hb hMul
  let n:=p*k
  have hp:=hb.1
  have hn:=hc.1
  have hcA:c∈attractingPeriodLocus d n:=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨd,_,hΨZeros⟩:=hGlobal n c hcA AC
  obtain ⟨ΨL,hΨL,hΨLEq,_,_,hFinite⟩:=hL41 n c hcA AC
  clear hGlobal hL41
  have hSubG:ball (0:ℂ) (1+eF)⊆ball 0 (1+eG):=ball_subset_ball (by linarith)
  have hSubL:ball (0:ℂ) (1+eF)⊆ball 0 (1+eL):=ball_subset_ball (by linarith)
  have hΨE:EqOn Ψ ΨL (ball 0 (1+eF)):=by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hΨ.mono hSubG) (hΨL.mono hSubL) (convex_ball _ _).isPreconnected
      (mem_ball_self (by linarith))
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw
    exact (hΨEq hw).trans (hΨLEq hw).symm
  have hΨ1:Ψ 1=F 1:=chart_boundary_eq (hΨ.continuousOn.mono (closedBall_subset_ball (by linarith))) hF
    (fun w hw=>(hΨEq hw).trans (hEq hw).symm) (by simp)
  obtain ⟨ΨP,J,Y,hΨP,hΨPEq,hΨPζ,hJ,hY,hJ0,hY0,hYd,hJData⟩:=
    hTransfer p k hk cPar c hcPar hcA AP AC FP F Ψ hFP hEqP hF hEq (hΨ.mono hSubG) hΨEq ζ hζ hPrim hAttach
  obtain ⟨V,hV,hV0,hVM⟩:=hCap p k hk cPar hcPar AP FP ΨP hFP hEqP hΨP hΨPEq ζ b hζ hPrim
    (hAttach ▸ hb) (hAttach ▸ hMul)
  clear hTransfer hCap
  have hmC:((d-1:ℕ):ℂ)≠0:=by exact_mod_cast (show d-1≠0 by omega)
  have hkC:(k:ℂ)≠0:=by exact_mod_cast (show k≠0 by omega)
  have hJin(w:ℂ)(hw:w∈ball (1:ℂ) r):J w∈ball ζ (δ/k):=by
    have hB:‖J w-ζ‖≤D₀*‖w-1‖/(k:ℝ)^2:=(hJData w (ball_subset_ball hrr hw)).2.1
    have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
    apply mem_ball_iff_norm.2
    apply hB.trans_lt
    rw [div_lt_div_iff₀ (sq_pos_of_pos hkR) hkR]
    have hDlt:D₀*‖w-1‖<δ/2:=by
      have hw':‖w-1‖<δ/(2*D₀):=(mem_ball_iff_norm.1 hw).trans_le hrδ
      have hh:‖w-1‖*(2*D₀)<δ:=(lt_div_iff₀ (by positivity)).1 hw'
      nlinarith
    have hh:=mul_lt_mul_of_pos_right hDlt hkR
    nlinarith [mul_le_mul_of_nonneg_left hk1 (mul_nonneg hδ.le hkR.le)]
  let U:=V∘J
  have hUA:AnalyticOnNhd ℂ U (ball 1 r):=fun w hw=>(hV (J w) (hJin w hw)).comp (hJ w (ball_subset_ball hrr hw))
  have hU1:U 1=b:=by simp [U,hJ0,hV0]
  have hUL(w:ℂ)(hw:w∈ball (1:ℂ) r):ExactPeriodicPoint d (Ψ w) (U w) p∧
      cycleMultiplier d (Ψ w) (U w) p=cycleMultiplier d (F 1) b p*exp (Y w/(k:ℂ)^2):=by
    obtain ⟨hPhys,_,_,_,hExp⟩:=hJData w (ball_subset_ball hrr hw)
    obtain ⟨hP,hMu⟩:=hVM (J w) (hJin w hw)
    rw [hPhys] at hP hMu
    refine ⟨hP,?_⟩
    change cycleMultiplier d (Ψ w) (V (J w)) p=_
    rw [hMu,hMul,hExp,mul_pow,←Complex.exp_nat_mul]
    congr 2
    field_simp [hmC,hkC]
  obtain ⟨W,Z₀,β,hW,hWU,hZ₀,hZ₀Y,hData,_,hArea⟩:=actual_interior_calibrated_area hd hk E hE hc AC
    hF hEq hInj hRoot hb (hMul.symm ▸ hPrim) hr hr1 hD₀.le hΨEq hUA (hY.mono (ball_subset_ball hrr))
    hU1 hY0 hUL (fun w hw=>(hJData w (ball_subset_ball hrr hw)).2.2.2.1)
  have hBranch:Branch Ψ p (ball 0 1) W:=⟨hW.differentiableOn,fun w hw=>(hData w hw).1.2⟩
  have hCycle(w:ℂ)(hw:w∈ball (0:ℂ) 1):∃z,ExactPeriodicPoint d (Ψ w) z (k*p)∧‖cycleMultiplier d (Ψ w) z (k*p)‖=‖w‖^(d-1):=by
    have hC:Ψ w∈attractingPeriodLocus d n:=by
      rw [hΨEq hw]
      have hC':c∈connectedComponentIn (hyperbolicLocus d) c:=mem_connectedComponentIn ⟨n,0,hc.periodic,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
      exact attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hC' hcA (AC.ψ_maps hw)
    obtain ⟨z,hz,hAt⟩:=hC
    have hMul:=attractingMultiplier_eq_of_exact_attracting hd hz hAt
    rw [hΨEq hw,AC.normalize w hw] at hMul
    rw [Nat.mul_comm k p]
    refine ⟨z,hz,?_⟩
    change ‖cycleMultiplier d (Ψ w) z n‖=‖w‖^(d-1)
    rw [hΨEq hw,←hMul,norm_pow]
  have hCrit:∀w∈ball (0:ℂ) (1+eF),w≠0→∀i j:ℕ,i < j → j≤2*(k*p) → orbitPoint d (Ψ w) 0 i≠orbitPoint d (Ψ w) 0 j:=by
    intro w hw h0 i j hij hj
    have hwB:‖w‖<1+σ/(2:ℝ)^2:=(mem_ball_zero_iff.1 hw).trans_le (by nlinarith [heFσ])
    have hInj:InjOn (fun i:ℕ=>orbitPoint d (ΨL w) 0 i) (Iic (2*n)):=(hFinite 2 le_rfl w hwB).2 h0
    rw [hΨE hw]
    intro heq
    rw [Nat.mul_comm k p] at hj
    exact (Nat.ne_of_lt hij) (hInj (mem_Iic.2 (by omega)) (mem_Iic.2 hj) heq)
  have hLower:∀ζ:ℂ,‖ζ‖=1→∀μ∈ball ζ ρ,∀z,minimalPeriod (UnboundedAreaMultiplierSpeed.f (Ψ μ)) z=p→ε≤‖UnboundedAreaMultiplierSpeed.m p (Ψ μ) z‖:=by
    intro v hv μ hμ z hz
    rw [m_eq_actual]
    exact hLow Ψ p k hp hk (hΨ.mono hSubG).differentiableOn hCycle hCrit v hv μ hμ z ⟨hp,hz⟩
  obtain ⟨B,hB,hBW,hBlam⟩:=hCollar hp hk hkK Ψ W Z₀ β (ζ^(d-1)) hPrim
    (hΨ.mono hSubG).differentiableOn hBranch
    (fun w hw=>by rw [m_eq_actual];exact (hData w hw).2.1) hLower
    (fun w hw=>by rw [m_eq_actual,←hMul];exact (hData w hw).2.2)
    (fun w hw=>⟨(hArea w hw).1,(hArea w hw).2.1⟩) (fun w hw=>(hArea w hw).2.2)
  let A:=ball (1:ℂ) r∩ball 0 (1+τ)
  have hBHol:AnalyticOnNhd ℂ B (ball 0 (1+τ)):=hB.diff.analyticOnNhd isOpen_ball
  have hBE:EqOn B U A:=by
    let s:=min (1/4:ℝ) (r/2)
    have hs:0<s:=by dsimp[s];positivity
    let w₀:ℂ:=((1-s:ℝ):ℂ)
    have hw₀:w₀∈ball (1:ℂ) r∩ball 0 1:=by
      constructor
      · rw [mem_ball_iff_norm,show w₀-1=((-s:ℝ):ℂ) by dsimp[w₀];push_cast;ring,Complex.norm_real,Real.norm_of_nonpos (by linarith)]
        have h:s≤r/2:=min_le_right _ _;linarith
      · rw [mem_ball_zero_iff,show ‖w₀‖=1-s by dsimp[w₀];rw [Complex.norm_real,Real.norm_of_nonneg (by have:s≤1/4:=min_le_left _ _;linarith)]];linarith
    have hsub:ball (0:ℂ) 1⊆ball 0 (1+τ):=ball_subset_ball (by linarith)
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hBHol.mono inter_subset_right) (hUA.mono inter_subset_left)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨hw₀.1,hsub hw₀.2⟩
    filter_upwards [isOpen_ball.mem_nhds hw₀.1,isOpen_ball.mem_nhds hw₀.2] with w hw hw'
    exact (hBW hw').trans (hWU ⟨hw,hw'⟩)
  have hB1:B 1=b:=(hBE  ⟨mem_ball_self hr,mem_ball_zero_iff.2 (by simp;linarith)⟩).trans hU1
  have hSubτ:ball (0:ℂ) (1+τ)⊆ball 0 (1+eG):=ball_subset_ball (by linarith [hτe,heFG])
  have hInact(w:ℂ)(hw:‖w‖=1)(hPow:w^(d-1)=1)(hne:w≠1):deriv Ψ w=0:=
    actual_satellite_coroot_derivative hd hk E hE hc AC hF hEq hInj hRoot hb (hMul.symm ▸ hPrim) heG hΨ hΨEq hw hPow hne
  obtain ⟨Z,hLog⟩:=actual_finite_extended_mark_log (K:=(K:ℝ)) hd hk hτ (by exact_mod_cast hkK) hε hε1 hCβ hr hζ
    (hΨ.mono hSubτ) hBHol (fun w hw=>⟨hp,hB.per w hw⟩)
    (fun w hw=>by simpa only [m_eq_actual] using hBlam w hw)
    hB1 hBW hZ₀ (hY.mono (ball_subset_ball hrr)) hY0 hYd
    (fun w hw=>by rw [hBE hw,←hMul];exact (hUL w hw.1).2)
    (fun w hw=>by rw [←hMul];exact (hData w hw).2.2)
    hZ₀Y (fun w hw=>(hData w hw).2.1) hArea hInact
  have heG':e≤eG:=by dsimp[e];linarith
  have hSub:ball (0:ℂ) (1+e)⊆ball 0 (1+eG):=ball_subset_ball (by linarith)
  refine ⟨Ψ,Z,B,hΨ.mono hSub,hΨEq,hΨ1,hB1,fun w hw=>hΨB w (hSub hw),?_,
    fun w hw=>hΨZeros w (hSub hw),hLog⟩
  intro w hw
  apply (hΨd w (hw.trans (by linarith))).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact div_le_div_of_nonneg_left (by positivity) he heG'
end GeneralMultibrot.UnboundedAreaFinitePriorActual
