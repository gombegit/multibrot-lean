/-
Private GeneralMultibrot research development.
Uniform actual visit data from a named parent-child satellite pair,
with physical center Frame and genuine child parameter/root chart.
-/
module
public import GeneralMultibrot.UnboundedActualSatelliteChartFrame
public import GeneralMultibrot.UnboundedActualMonodromy
public import GeneralMultibrot.UnboundedAllPhaseDirectedLimit
public import GeneralMultibrot.ActualLogParameterChartMatch
public import GeneralMultibrot.UnboundedRootUnconditional
public import GeneralMultibrot.UnboundedActualReciprocalSideTransfer
public import GeneralMultibrot.UnboundedAnnularNoncriticality
public import GeneralMultibrot.UnboundedActualUniformSatelliteFrame
public import GeneralMultibrot.UnboundedActualSatelliteParentMarkChart
public import GeneralMultibrot.UnboundedActualVertexFromParent
public import GeneralMultibrot.UnboundedPortraitLevels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualNamedSatelliteVertices
open UnboundedCuspTheory (CuspDegree)
open UnboundedMarkedMultiplierCover UnboundedActualCycLabels
open UnboundedActualCenterFrame UnboundedActualSatelliteChartFrame
open UnboundedActualMonodromy
open UnboundedAllPhaseDirectedLimit ActualLogParameterChartMatch UnboundedRootUnconditional
open ActualDynamicalRayOrder ActualDynamicalBoettcher ActualParameterBoettcher UnboundedParameterChart
open ParameterRaysCore
open UnboundedParentSide UnboundedActualReciprocalSideTransfer UnboundedA2
open UnboundedActualUniformSatelliteFrame UnboundedActualSatelliteParentMarkChart UnboundedActualVertexFromParent
open UnboundedNearRoot UnboundedNearRoot.Cyc UnboundedActualCenterCuspFamily CenterPhaseDynamics
open UnboundedActualCenterWind CenterContactDynamics
set_option maxHeartbeats 2600000

/-- Every genuine satellite attachment with prescribed root at conformal
coordinate 1 supplies uniformly the physical visit object, not just a
local scalar model. All chart radii and constants depend on d only. -/
theorem actual_uniform_named_satellite_vertices {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    :
    letI : CuspDegree := ⟨d,hd⟩
    ∃ ε K ρ l M t C₂ B RT C₁ σ : ℝ,1≤C₁∧0<σ∧0<ε ∧ ε<1/2 ∧ 0<K ∧ 0<ρ ∧ ε<ρ ∧ 0<l ∧ 0<M ∧ 0<t ∧ t≤ρ/8 ∧ ε<t ∧
      1≤C₂ ∧ 0<B ∧ 0<RT ∧
      ∀ p k : ℕ,2≤k → ∀ cPar c : ℂ,cPar∈attractingPeriodLocus d p → IsCenter d c (p*k) →
      ∀ APar : HyperbolicMultiplierChart d p cPar,∀ A : HyperbolicMultiplierChart d (p*k) c,
      ∀ FPar F : ℂ→ℂ,ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn F (closedBall (0:ℂ) 1) → EqOn F A.ψ (ball 0 1) → InjOn F (closedBall 0 1) →
      F 1∈closure (connectedComponentIn (hyperbolicLocus d) c) →
      ∀ ζ : ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(d-1)) k → F 1=FPar ζ →
      ∃ Y : Visits.Sat K (Real.log ε),Y.n=p*k ∧ Y.k=k ∧ Y.ψ 1=F 1 ∧ Y.ψ 0=c ∧
        ContinuousOn Y.ψ (ball 0 1) ∧ Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1 ∧
        (∃ j : ℕ,j<k ∧ Y.h=p*j ∧ (ζ^(d-1))^j=Complex.exp (logTurn/(k:ℂ))) ∧
        (∀ μ∈ball (1:ℂ) ε,‖deriv A.ψ 0‖/C₂≤‖deriv Y.ψ μ‖ ∧ ‖deriv Y.ψ μ‖≤C₂*‖deriv A.ψ 0‖) ∧
        (∀ v : ℂ,RT<‖v‖→v.im<0→Y.ψ (Complex.exp (T v))∈connectedComponentIn (hyperbolicLocus d) c) ∧
        (∀ v : ℂ,RT<‖v‖→B<v.im→Y.ψ (Complex.exp (T v))∈connectedComponentIn (hyperbolicLocus d) cPar) ∧
        ∃ P : ℂ→ℂ,EqOn Y.ψ P (ball 1 ε) ∧ AnalyticOnNhd ℂ P (ball 1 ρ) ∧ P 1=F 1 ∧
          (∀ μ : ℂ,‖μ-1‖≤ρ/8 → l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖) ∧
          (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
            l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
          InjOn P (closedBall (1:ℂ) t) ∧
          EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball 1 σ∩ball 0 1) ∧
        ∃ V : Vert Y.toCyc, ∃ β : ℂ→ℂ,
          AnalyticOnNhd ℂ β (ball 1 ε) ∧
          (∀ μ∈ball (1:ℂ) ε,ExactPeriodicPoint d (Y.ψ μ) (β μ) p) ∧
          cycleMultiplier d (F 1) (β 1) p=ζ^(d-1) ∧
          (∀ s : ℂ,s.re<Real.log ε→V.α 0 s=β (1+Complex.exp s)) ∧
          (∀ i j,Y.Same i j↔(p:ℤ)∣j-i) ∧
          (∀ J : ℝ,0<J→(sJ J).re<Real.log ε→Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J)) ∧
        ∃ D : UnboundedActualCenterFrame.Frame C₁,
          D.k=k∧D.nm=p∧
          (∀ i : ℤ,D.w i=orbitPoint d c 0 (UnboundedActualCycLabels.idx (k*p) i))∧
          ((D.S:Set ℂ)=centerMarks d c) ∧
          (∀ i : ℤ,D.P i 0∈phaseContacts d c (k*p) (UnboundedActualCycLabels.idx (k*p) i)) ∧
          ∃ (G:MarkedPhaseFamily d (k*p) c) (T:ℤ→CuspTuple),
            (∀i,GoodCusp d (k*p) c G (UnboundedActualCycLabels.idx (k*p) i) (D.P i) (T i)) ∧
            (∀i,D.F i=G.H (UnboundedActualCycLabels.idx (k*p) i)) ∧
            (∀i,(T i).η=D.η i ∧ (T i).y=D.y i ∧ (T i).τ=D.τ i) := by
  letI : CuspDegree := ⟨d,hd⟩
  obtain ⟨C₁,hC₁,hFrame⟩ := actual_uniform_physical_satellite_center_frame hd E hE
  obtain ⟨RPar,ρPar,σPar,hRPar,hρPar,hσPar,hρParR,hParentMark⟩ := actual_uniform_parent_mark_at_satellite hd
  obtain ⟨Rlog,hRlog,hRlog2,hLog⟩ := actual_log_satellite_all_phases hd
  obtain ⟨ρ,l,M,t,hρ,hl,hM,ht,htρ,hRoot⟩ := actual_uniform_satellite_root_chart hd
  obtain ⟨rSide,B,ρSide,tSide,MSide,hrSide,hB,hρSide,htSide,hMSide,hSides⟩ :=
    actual_uniform_satellite_parameter_sides hd (actual_uniform_annular_noncriticality hd)
  let R := min Rlog (min ρ (min ρSide RPar))
  have hR : 0<R := lt_min hRlog (lt_min hρ (lt_min hρSide hRPar))
  let ρSmall := min (ρ/8) (min t ρPar)
  have hρSmall : 0<ρSmall := lt_min (by positivity) (lt_min ht hρPar)
  have hρSmallρ : ρSmall≤ρ := (min_le_left _ _).trans (by linarith)
  have hRρ : R≤ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hRSide : R≤ρSide := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRParR : R≤RPar := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρSmallPar : ρSmall≤ρPar := (min_le_right _ _).trans (min_le_right _ _)
  let σ := min (1/2:ℝ) (ρ/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hσ : 0<σ := by
    have hD : 0<((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
    unfold σ
    positivity
  obtain ⟨ε,K,hε,hε2,hεR,hερSmall,hK,hSat⟩ := actual_satellite_chart_frame hC₁ hR hρSmall hσ
  obtain ⟨RT,hRT,hRecip⟩ := actual_uniform_reciprocal_sides (d:=d) (B:=B) hε hrSide
  let C₂ := max 1 (max (1/l) M)
  have hC₂ : 1≤C₂ := le_max_left _ _
  have hC₂M : M≤C₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₂l : 1/l≤C₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hlC : 1/C₂≤l := by
    rw [div_le_iff₀ (by linarith : 0<C₂)]
    have hh := (div_le_iff₀ hl).1 hC₂l
    simpa only [mul_comm C₂ l] using hh
  have hερ : ε<ρ := hερSmall.trans_le hρSmallρ
  have hεt : ε<t := hερSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨ε,K,ρ,l,M,t,C₂,B,RT,C₁,σ,hC₁,hσ,hε,hε2,hK,hρ,hερ,hl,hM,ht,htρ,hεt,hC₂,hB,hRT,?_⟩
  intro p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hCl ζ hζ hPrim hAttach
  have hk0 : 0<k := by omega
  have hζM : ζ^(d-1)≠1 := by
    intro he
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one 1 (by rw [he,one_pow])))
  obtain ⟨z₀,hz₀,hMu,_⟩ := boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hζM
  let c₀ := F 1
  have hz : ExactPeriodicPoint d c₀ z₀ p := by rw [show c₀=FPar ζ from hAttach];exact hz₀
  have hμ : cycleMultiplier d c₀ z₀ p=ζ^(d-1) := by rw [show c₀=FPar ζ from hAttach];exact hMu
  have hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k := hμ.symm ▸ hPrim
  have hcAt : c∈attractingPeriodLocus d (p*k) := ⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  have hcHyp : c∈hyperbolicLocus d := hc.hasAttractingCycle hd
  have hc0 : A.center=c := by
    have hZ : attractingMultiplier d (p*k) c=0 := by
      rw [attractingMultiplier_eq_of_exact_attracting hd hc (by rw [hc.multiplier_zero hd,norm_zero];norm_num),hc.multiplier_zero hd]
    exact (A.center_unique hd (mem_connectedComponentIn hcHyp) hZ).symm
  obtain ⟨C,Z,h,hC,hZ,hh,hph,hkh,hord,hData,hCto,hZto,hDir⟩ := hLog p k hk c₀ z₀ hz hξ
  obtain ⟨P,hP,hP1,hPA,hMarked,hDer,hLip,hInj⟩ := hRoot p k hk c₀ z₀ hz hξ c hcAt A F hF hEq rfl
  have hRL : logHalfPlane R⊆logHalfPlane Rlog := by
    intro s hs
    exact lt_of_lt_of_le hs (Real.log_le_log hR (min_le_left _ _))
  have hP_R : AnalyticOnNhd ℂ P (ball 1 R) := hP.mono (ball_subset_ball hRρ)
  have hCeq := actual_log_parameter_chart_match hd hk hz hξ hcAt A hF hEq rfl hR hσ hP_R hP1 hPA
    (hC.mono hRL) (fun s hs=>⟨(hData s (hRL hs)).1,(hData s (hRL hs)).2.1⟩) hCto hZto
  obtain ⟨j,hjk,hhj,hμj⟩ := actual_log_turn_rotation hd hk hz hξ hRlog hC hZ hph hkh hh hData hCto hZto
  obtain ⟨ν,hνk,hνC,hνexp⟩ := (Complex.isPrimitiveRoot_iff (ζ^(d-1)) k hk0.ne').1 hPrim
  have hν : ζ^(d-1)=phaseAngle ((ν:ℝ)/k) := by
    rw [←hνexp]
    unfold phaseAngle
    congr 1
    push_cast
    ring
  have hνμ : cycleMultiplier d c₀ z₀ p=Complex.exp ((ν:ℂ)*logTurn/(k:ℂ)) := by
    rw [hμ,←hνexp]
    unfold logTurn
    congr 1
    ring
  have hInv : (k:ℤ)∣(ν:ℤ)*(j:ℤ)-1 := rotation_inverse_congruence hk0 hνμ hμj
  obtain ⟨D,hDk,hDp,hDν,hDj,hDw,hDS,hDC,G,Tc,hTc,hGF,hTau⟩ := hFrame p k hk cPar c hcPar hc APar A FPar F hFPar hEqPar hF hEq hFInj hCl
    ζ hζ hPrim hAttach ν j hν hInv
  have hDn : D.n=p*k := by simp only [Frame.n,hDk,hDp,mul_comm]
  have hDh : (h:ℤ)=D.h := by simp only [Frame.h,hDj,hDp,hhj,Nat.cast_mul,mul_comm]
  have hDlabels : ∀ i,D.w i=orbitPoint d A.center 0 (idx (p*k) i) := by
    intro i
    rw [hc0,hDw,mul_comm p k]
    rfl
  have hSmall : logHalfPlane (2*ε)⊆logHalfPlane R := by
    intro s hs
    exact lt_trans hs (Real.log_lt_log (by positivity) hεR)
  obtain ⟨Y,hYn,hYk,hYh,hYc,hYP,hYcont,hYimage,hY0,hYrad,a,ha,hYshift⟩ := hSat hk hz hξ A (hC.mono hRL) (hZ.mono hRL) hph hkh hord
    (fun s hs=>hData s (hRL hs)) hCto hZto hDir hP1 (hP.mono (ball_subset_ball hρSmallρ)) hPA (fun s hs=>hCeq (hSmall hs)) D hDn hDh hDlabels
  have hY1 : Y.ψ 1=F 1 := (hYP (mem_ball_self hε)).trans hP1
  have hYDer : ∀ μ∈ball (1:ℂ) ε,‖deriv A.ψ 0‖/C₂≤‖deriv Y.ψ μ‖ ∧ ‖deriv Y.ψ μ‖≤C₂*‖deriv A.ψ 0‖ := by
    intro μ hμ
    have hEqd : Y.ψ=ᶠ[𝓝 μ] P := (isOpen_ball.eventually_mem hμ).mono hYP
    rw [hEqd.deriv_eq]
    have hh := hDer μ (((mem_ball_iff_norm.1 hμ).trans hερSmall).le.trans (min_le_left _ _))
    constructor
    · refine le_trans ?_ hh.1
      rw [div_eq_mul_one_div,mul_comm (‖deriv A.ψ 0‖) _]
      exact mul_le_mul_of_nonneg_right hlC (norm_nonneg _)
    · exact hh.2.trans (mul_le_mul_of_nonneg_right hC₂M (norm_nonneg _))
  obtain ⟨Q,hQ,hQ1,hQA,hQInj,hQDer,hQChild,hQParent⟩ := hSides p k hk cPar c hcPar hcAt APar A FPar F hFPar hEqPar hF hEq ζ hζ hPrim hAttach
  let σQ := min (1/2:ℝ) (ρSide/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hσQ : 0<σQ := by
    have hD : 0<((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
    unfold σQ
    positivity
  have hQ_R : AnalyticOnNhd ℂ Q (ball 1 R) := hQ.mono (ball_subset_ball hRSide)
  have hCeqQ := actual_log_parameter_chart_match hd hk hz hξ hcAt A hF hEq rfl hR hσQ hQ_R hQ1 hQA
    (hC.mono hRL) (fun s hs=>⟨(hData s (hRL hs)).1,(hData s (hRL hs)).2.1⟩) hCto hZto
  have hPQ := log_chart_coincidence hR (hP1.trans hQ1.symm) hCeq hCeqQ
  have hYQ : EqOn Y.ψ Q (ball 1 ε) := hYP.trans (hPQ.mono (ball_subset_ball (by linarith)))
  obtain ⟨hYChild,hYParent⟩ := hRecip cPar c Q Y.ψ hYQ hQChild hQParent
  obtain ⟨Pp,Bp,hPp,hPp1,hPpA,hBp,hBp1,hBpExact⟩ := hParentMark p k hk cPar c hcPar hcAt APar A
    FPar F hFPar hEqPar hF hEq ζ z₀ hζ hPrim hAttach hz hμ
  have hCeqPp := actual_log_parameter_chart_match hd hk hz hξ hcAt A hF hEq rfl hR hσPar
    (hPp.mono (ball_subset_ball hRParR)) hPp1 hPpA
    (hC.mono hRL) (fun s hs=>⟨(hData s (hRL hs)).1,(hData s (hRL hs)).2.1⟩) hCto hZto
  have hPPp := log_chart_coincidence hR (hP1.trans hPp1.symm) hCeq hCeqPp
  have hYPp : EqOn Y.ψ Pp (ball 1 ε) := hYP.trans (hPPp.mono (ball_subset_ball (by linarith)))
  let BLog := fun s : ℂ=>Bp (1+Complex.exp s)
  have hMem : ∀ s∈logHalfPlane ε,1+Complex.exp s∈ball (1:ℂ) ε := by
    intro s hs
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_exp]
    exact (Real.exp_lt_exp.2 hs).trans_eq (Real.exp_log hε)
  have hEρ : ε≤ρPar := hερSmall.le.trans hρSmallPar
  have hBLogA : AnalyticOnNhd ℂ BLog (logHalfPlane ε) := by
    intro s hs
    exact AnalyticAt.comp_of_eq (g:=Bp) (hBp _ (ball_subset_ball hEρ (hMem s hs)))
      (analyticAt_const.fun_add analyticAt_id.cexp) rfl
  have hBLogP : ∀ s∈logHalfPlane ε,ExactPeriodicPoint d (C s) (BLog s) p := by
    intro s hs
    rw [hCeqPp (lt_trans hs (Real.log_lt_log hε (by linarith)))]
    exact hBpExact _ (ball_subset_ball hEρ (hMem s hs))
  have hBLogT : Tendsto BLog (comap Complex.re atBot) (𝓝 z₀) := by
    rw [←hBp1]
    exact (hBp 1 (mem_ball_self hρPar)).continuousAt.tendsto.comp (by simpa using tendsto_exp_comap_re_atBot.const_add (1:ℂ))
  have hYh' : Y.h=p*j := hYh.trans hhj
  have hWshift : ∀ i,Y.w i=mark d (p*k) C Z (i+(a:ℤ)) := hYshift
  have hLogSmall : logHalfPlane ε⊆logHalfPlane Rlog := by
    intro s hs
    exact hRL (lt_trans hs (Real.log_lt_log hε (by linarith)))
  obtain ⟨V,hV,hVr⟩ := actual_vertices_of_marked_parent hε hk hInv hz hξ (C:=C) (Z:=Z) (B:=BLog)
    Y.toCyc hYn hYk hYh' hYc hWshift (fun s hs=>(hData s (hLogSmall hs)).1)
    hBLogP (hC.mono hLogSmall) hBLogA hCto hZto hBLogT
  let β := mark d p Pp Bp (a:ℤ)
  have hβ : AnalyticOnNhd ℂ β (ball 1 ε) := by
    intro μ hμ
    exact AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>orbitPoint d v.1 v.2 (idx p a))
      (analyticAt_orbitPoint_joint d (idx p a) (Pp μ,Bp μ))
      ((hPp μ (ball_subset_ball (hEρ.trans hρParR) hμ)).prod (hBp μ (ball_subset_ball hEρ hμ))) rfl
  have hβP : ∀ μ∈ball (1:ℂ) ε,ExactPeriodicPoint d (Y.ψ μ) (β μ) p := by
    intro μ hμ
    rw [hYPp hμ]
    exact mark_exact (hBpExact _ (ball_subset_ball hEρ hμ)) _
  have hβ1 : cycleMultiplier d (F 1) (β 1) p=ζ^(d-1) := by
    unfold β mark
    rw [hBp1,hPp1,cycleMultiplier_periodic_shift hz.periodic,hμ]
  have hα0 : ∀ s : ℂ,s.re<Real.log ε→V.α 0 s=β (1+Complex.exp s) := by
    intro s hs
    rw [hV 0,show (0:ℤ)+(a:ℤ)=a by ring]
    unfold β BLog mark
    rw [hCeqPp (lt_trans hs (Real.log_lt_log hε (by linarith)))]
    rfl
  have hSame : ∀ i l,Y.Same i l↔(p:ℤ)∣l-i := fun i l=>same_parent_iff Y.toCyc hYn hYh' hInv i l
  have hRad : ∀ J : ℝ,0<J→(sJ J).re<Real.log ε→Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J) := by
    intro J hJ hs
    have hU0 : 0<Real.exp (-1/J) := Real.exp_pos _
    have hU1 : Real.exp (-1/J)<1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hJ)
    have hδ : 1-Real.exp (-1/J)<ε := by
      rw [sJ_re] at hs
      exact (Real.log_lt_log_iff (sub_pos.2 hU1) hε).1 hs
    have h := hYrad _ hU0 hU1 hδ
    unfold diskRad
    convert h using 2
    rw [←Real.exp_mul]
    congr 1
    ring
  refine ⟨Y,hYn,hYk,hY1,by rw [hY0,A.ψ_zero,hc0],hYcont,hYimage,
    ⟨j,hjk,hYh',by rwa [←hμ]⟩,hYDer,hYChild,hYParent,P,hYP,hP,hP1,hDer,hLip,hInj,hPA,
    V,β,hβ,hβP,hβ1,hα0,hSame,hRad,D,hDk,hDp,?_,hDS,?_,G,Tc,?_,?_,hTau⟩
  · intro i
    simpa only [UnboundedCenterIntegerIndex.idx,UnboundedActualCycLabels.idx] using hDw i
  · intro i
    simpa only [UnboundedCenterIntegerIndex.idx,UnboundedActualCycLabels.idx] using hDC i
  · intro i
    simpa only [UnboundedCenterIntegerIndex.idx,UnboundedActualCycLabels.idx] using hTc i
  · intro i
    simpa only [UnboundedCenterIntegerIndex.idx,UnboundedActualCycLabels.idx] using hGF i

end GeneralMultibrot.UnboundedActualNamedSatelliteVertices
