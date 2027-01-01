/- Uniform actual capture chart, with literal old Frame contact,
actual filled co-root continuation, L4.1 clearance, and the physical
multiplier defect. Every later ray profile uses this same chart. -/
module
public import GeneralMultibrot.UnboundedAllPriorSatFunction
public import GeneralMultibrot.UnboundedActualCaptureCenterMark
public import GeneralMultibrot.UnboundedMovingFilledPi
public import GeneralMultibrot.UnboundedActualCaptureBasic
public import GeneralMultibrot.UnboundedActualFilledStep
public import GeneralMultibrot.UnboundedFilledUnitCapLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureCenterMark GeneralMultibrot.UnboundedMovingFilledPi
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedMovingCommonDomain
open GeneralMultibrot.UnboundedMovingMarkedLog GeneralMultibrot.UnboundedMovingActualSatFunction
open GeneralMultibrot.UnboundedMovingActualPi GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedMovingNavigation
open GeneralMultibrot.UnboundedActualFilledStep GeneralMultibrot.UnboundedFilledUnitCapLabels
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedAllPriorSatFunction
namespace GeneralMultibrot.UnboundedAllPriorCaptureChart
set_option maxHeartbeats 2100000
variable [Deg:CuspDegree]

/-- All-degree uniform physical chart data for capture. The designated
old root is aligned at the center and remains the chosen physical
periodic mark under every cap continuation. -/
theorem actual_uniform_all_prior_capture_chart (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃e σ a Cξ:ℝ,0<e∧0<σ∧0<a∧a≤1/4∧a≤e/2∧1≤Cξ∧
    ∀{Cframe:ℝ}(F:Frame Cframe), 
    ∀{cPar c:ℂ},cPar∈attractingPeriodLocus Deg.d F.nm → IsCenter Deg.d c (F.nm*F.k) → 
    ∀ (AP:HyperbolicMultiplierChart Deg.d F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (F.nm*F.k) c)
      (FP FC:ℂ → ℂ),
      ContinuousOn FP (closedBall (0:ℂ) 1) → EqOn FP AP.ψ (ball 0 1) → 
      ContinuousOn FC (closedBall (0:ℂ) 1) → EqOn FC AC.ψ (ball 0 1) → InjOn FC (closedBall 0 1) → 
      (FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)) → AC.ψ 0=c → 
      (∀i:ℤ,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i)) → 
      ∀ζ z₀:ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(Deg.d-1)) F.k → FC 1=FP ζ → 
      ExactPeriodicPoint Deg.d (FC 1) z₀ F.nm → cycleMultiplier Deg.d (FC 1) z₀ F.nm=ζ^(Deg.d-1) → 
      ∃Ψ B:ℂ → ℂ,
        AnalyticOnNhd ℂ Ψ (ball 0 (1+e))∧EqOn Ψ AC.ψ (ball 0 1)∧
        AnalyticOnNhd ℂ B (ball 0 (1+e))∧(∀μ∈ball (0:ℂ) (1+e),ExactPeriodicPoint Deg.d (Ψ μ) (B μ) F.nm)∧
        (∀i,contactLabels Deg.d F.nm c (B 0) i=F.P (i+1) 0)∧B 0=F.P 1 0∧
        (∀μ∈ball (0:ℂ) (1+e),‖(cycleMultiplier Deg.d (Ψ μ) (B μ) F.nm)⁻¹-(ζ^(Deg.d-1))⁻¹‖≤Cξ/F.k^2)∧
        (∀x∈Om 1 e,x^(Deg.d-1)=1 → ∀z,PeriodicPointOfPeriod Deg.d (Ψ x) z (F.nm*F.k) → 
          cycleMultiplier Deg.d (Ψ x) z (F.nm*F.k)=1 → GoodMark Deg.d (F.nm*F.k) Ψ x z)∧
        (∀φ:ℂ → ℂ,AnalyticOnNhd ℂ φ (ball 0 1) → MapsTo φ (ball 0 1) (Om 1 e) → 
          ∀z,GoodMark Deg.d (F.nm*F.k) Ψ (φ 0) z → 
          ∃Y:ℂ → ℂ,AnalyticOnNhd ℂ Y (ball 0 1)∧Y 0=z∧∀t∈ball (0:ℂ) 1,GoodMark Deg.d (F.nm*F.k) Ψ (φ t) (Y t))∧
        (∀μ∈ball (0:ℂ) (1+e),μ≠0 → InjOn (fun l:ℕ=>criticalOrbit Deg.d (Ψ μ) l) (Iic (2*(F.nm*F.k))))∧
        ∀{η:ℂ},‖η‖=1 → ∀δ:ℝ,0<δ → δ≤1 → δ≤‖η-1‖ → 
        (∀w∈Pi 1 a η δ,‖w‖<1+e/2∧(∀u:ℂ,u^1=1 → δ/4≤‖w-u‖)∧
          a*δ^2/F.k≤1-(‖cycleMultiplier Deg.d (Ψ w) (B w) F.nm‖^F.k)⁻¹)∧
        ∀ε:ℝ,0<ε → ε≤1/2 → ε≤a*δ^2 → ∀N:ℕ,2≤N → ε≤σ/((4*N:ℕ):ℝ)^2 → 
          ball η ε⊆Om 1 e∧∃Z:ℂ → ℂ,Basic Deg.d F.nm F.k N (ball (0:ℂ) 1∪ball η ε) Ψ Z B:=by
  obtain ⟨e₀,C,cV,he₀,hC,hcV,hSat⟩:=actual_uniform_all_prior_sat_function E hE
  obtain ⟨e,σ,U,he,hee,hσ,heσ,_,_,_,hL41⟩:=actual_uniform_moving_domain Deg.hd he₀
  obtain ⟨a,ha,ha1,hae,hDef⟩:=actual_filled_pi_deficit Deg.hd he₀ he hee hC hcV
  let M:=((Deg.d-1:ℕ):ℝ)*C
  let Cξ:=max (2*M) ((M+1)*(Real.exp M+1))
  have hD1:(1:ℝ)≤((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤Deg.d-1 by have:=Deg.hd;omega)
  have hM:1≤M:=by unfold M;nlinarith
  have hCξ:1≤Cξ:=(show 1≤2*M by linarith).trans (le_max_left _ _)
  refine ⟨e,σ,a,Cξ,he,hσ,ha,ha1,hae,hCξ,?_⟩
  intro Cframe F cPar c hcPar hc AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenter hContact ζ z₀ hζ hPrim hAttach hz hMult
  obtain ⟨Ψ,Zlog,B₀,hΨ,hΨEq,hΨ1,hB1,hLog₀,hLower⟩:=
    hSat F.nm F.k F.two_le cPar c hcPar hc AP AC FP FC
      hFP hEqP hFC hEq hInj hRoot ζ z₀ hζ hPrim hAttach hz hMult
  have hPrimReal:IsPrimitiveRoot (cycleMultiplier Deg.d (FC 1) z₀ F.nm) F.k:=hMult.symm ▸ hPrim
  obtain ⟨B,hLog,hAlign,hB0⟩:=actual_align_frame_old_mark F E hE hc hRoot hz hPrimReal hContact AC hCenter hFC hEq hInj rfl
    hΨEq he₀ hΨ hLog₀ hB1
  have hDsub:ball (0:ℂ) (1+e)⊆ball 0 (1+e₀):=ball_subset_ball (by linarith)
  have hkR:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
  have hOld:∀μ∈ball (0:ℂ) (1+e),‖(cycleMultiplier Deg.d (Ψ μ) (B μ) F.nm)⁻¹-(ζ^(Deg.d-1))⁻¹‖≤Cξ/F.k^2:=by
    intro μ hμ
    have hk0:0<(F.k:ℝ):=by linarith
    by_cases hLarge:M≤(F.k:ℝ)^2
    · have h:=actual_old_inverse_log_bound hζ (by have:=F.two_le;omega) hLog hLarge (hDsub hμ)
      have h':‖(cycleMultiplier Deg.d (Ψ μ) (B μ) F.nm)⁻¹-(ζ^(Deg.d-1))⁻¹‖≤2*M/(F.k:ℝ)^2:=by
        simpa [M,mul_assoc] using h
      exact h'.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · have hSmall:(F.k:ℝ)^2≤M+1:=by linarith
      have hZ:‖Zlog μ‖≤C:=hLog.bound μ (hDsub hμ)
      have hRe:-(Zlog μ).re≤C:=(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hZ)
      have hE:-(((Deg.d-1:ℕ):ℝ)*(Zlog μ).re/(F.k:ℝ)^2)≤M:=by
        rw [←neg_div,←mul_neg,div_le_iff₀ (sq_pos_of_pos hk0)]
        have hX:=mul_le_mul_of_nonneg_left hRe (show 0≤((Deg.d-1:ℕ):ℝ) by positivity)
        have hY:M≤M*(F.k:ℝ)^2:=le_mul_of_one_le_right (by linarith) (by nlinarith)
        exact hX.trans hY
      have hξ:‖(ζ^(Deg.d-1))⁻¹‖=1:=by rw [norm_inv,norm_pow,hζ,one_pow,inv_one]
      have hI:‖(cycleMultiplier Deg.d (Ψ μ) (B μ) F.nm)⁻¹‖≤Real.exp M:=by
        rw [norm_inv,old_norm_multiplier hζ hLog (hDsub hμ),←Real.exp_neg]
        exact Real.exp_le_exp.2 hE
      have hD:= (norm_sub_le ((cycleMultiplier Deg.d (Ψ μ) (B μ) F.nm)⁻¹) ((ζ^(Deg.d-1))⁻¹)).trans
        (add_le_add hI hξ.le)
      refine hD.trans ?_
      apply (le_div_iff₀ (sq_pos_of_pos hk0)).2
      exact (mul_le_mul_of_nonneg_left hSmall (by positivity)).trans (by rw [mul_comm];exact le_max_right _ _)
  obtain ⟨hAtOne,hLift⟩:=actual_filled_coroot_compatibility Deg.hd F.two_le E hE hc AC hFC hEq hInj hRoot hz hPrimReal he (hΨ.mono hDsub) hΨEq
  have hcA:c∈attractingPeriodLocus Deg.d (F.nm*F.k):=⟨0,hc,by rw [hc.multiplier_zero Deg.hd,norm_zero];norm_num⟩
  have hL:=hL41 _ c hcA AC Ψ hΨ hΨEq
  have hNo:∀μ∈ball (0:ℂ) (1+e),μ≠0 → InjOn (fun l:ℕ=>criticalOrbit Deg.d (Ψ μ) l) (Iic (2*(F.nm*F.k))):=by
    intro μ hμ
    exact (hL 2 le_rfl μ hμ (by have hh:=mem_ball_zero_iff.1 hμ;norm_num;linarith)).2
  refine ⟨Ψ,B,hΨ.mono hDsub,hΨEq,hLog.mark_hol.mono hDsub,fun μ hμ=>hLog.period μ (hDsub hμ),hAlign,hB0,hOld,hAtOne,?_,hNo,?_⟩
  · intro φ hφ hMap z hz
    exact hLift isOpen_ball (convex_ball _ _) φ hφ hMap 0 (mem_ball_self one_pos) z hz
  · intro η hη δ hδ hδ1 hηδ
    have hSep:∀u:ℂ,u^1=1 → δ≤‖η-u‖:=fun u hu=>by rw [pow_one] at hu;rw [hu];exact hηδ
    have hDP:∀w∈Pi 1 a η δ,‖w‖<1+e/2∧(∀u:ℂ,u^1=1 → δ/4≤‖w-u‖)∧
        a*δ^2/F.k≤1-(‖cycleMultiplier Deg.d (Ψ w) (B w) F.nm‖^F.k)⁻¹:=
      hDef F.nm F.k F.two_le ζ hζ Ψ Zlog B hLog hLower η hη δ hδ hδ1 hSep
    refine ⟨hDP,?_⟩
    intro ε hε hε1 hεa N hN hεσ
    have hMap:ball η ε⊆Om 1 e:=by
      intro μ hμ
      have hμP:μ∈Pi 1 a η δ:=Or.inr (ball_subset_ball hεa hμ)
      obtain ⟨hN,hSep',_⟩:=hDP μ hμP
      refine ⟨by linarith,?_,?_⟩
      · intro h
        have hh:=mem_ball_iff_norm.1 hμ
        rw [h,zero_sub,norm_neg,hη] at hh
        linarith
      · intro h
        rw [pow_one] at h
        have hh:=hSep' 1 (one_pow 1)
        rw [h,sub_self,norm_zero] at hh
        linarith
    obtain ⟨Z,hZ,hZ0,hZP⟩:=actual_filled_unit_cap_cycle Deg.hd AC hη hε (by linarith) he (hΨ.mono hDsub) hΨEq hAtOne hMap
    have hεe:ε≤e:=by
      have hδ2:δ^2≤1:=by nlinarith
      have h:=mul_le_of_le_one_right ha.le hδ2
      linarith
    refine ⟨hMap,Z,basic_of_l41 Deg.hd F.nm_pos F.two_le hN hη hε he hεe hεσ (hΨ.mono hDsub) hZ
      (hLog.mark_hol.mono hDsub) hZ0 hZP (fun μ hμ=>hLog.period μ (hDsub hμ)) hL⟩

end GeneralMultibrot.UnboundedAllPriorCaptureChart
