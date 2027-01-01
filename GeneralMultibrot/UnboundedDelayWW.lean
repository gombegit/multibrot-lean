/- Genuine satellite-center quotient estimate (Section 8.3): actual
near-root sample, physical basin ratio, center contact, and fixed-degree
Schottky/Harnack. No diameter or uniform radius-delay hypothesis. -/
module
public import GeneralMultibrot.UnboundedDelayBasinRatio
public import GeneralMultibrot.UnboundedDelayRootSample
public import GeneralMultibrot.UnboundedActualCenterSigma
public import GeneralMultibrot.UnboundedDelayMotionCompare
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedDelaySchottky
open GeneralMultibrot.UnboundedCenterVRadius
open GeneralMultibrot.UnboundedDelayRootSample
open GeneralMultibrot.UnboundedDelayBasinRatio
open GeneralMultibrot.UnboundedDelayMotionCompare
open GeneralMultibrot.UnboundedActualCenterSigma
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.UnboundedDelayWW
set_option maxHeartbeats 2000000

noncomputable def W (d p k:ℕ) (ψ:ℂ → ℂ) (ζ:ℂ):ℂ:=
  V d (p*k) ψ ζ/orbitPoint d (ψ ζ) 0 p

lemma V_eq_at_center {d n:ℕ} {c:ℂ} (A:HyperbolicMultiplierChart d n c)
    {ψ:ℂ → ℂ} (hEq:EqOn ψ A.ψ (ball (0:ℂ) 1)):
    V d n ψ 0=V d n A.ψ 0:=by
  simp only [V,dslope_same]
  have he:(fun z:ℂ=>criticalOrbit d (ψ z) n)=ᶠ[𝓝 (0:ℂ)] (fun z:ℂ=>criticalOrbit d (A.ψ z) n):=
    (isOpen_ball.eventually_mem (mem_ball_self (x:=(0:ℂ)) one_pos)).mono
      (fun z hz=>congrArg (fun x=>criticalOrbit d x n) (hEq hz))
  exact he.deriv_eq

lemma distinct_marks {d n:ℕ} {ψ:ℂ → ℂ} (h0:IsCenter d (ψ 0) n)
    {σ:ℝ} (h41:∀ w:ℂ,‖w‖ < 1+σ/4 → w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (2*n)))
    {ζ:ℂ} (hζ:‖ζ‖ < 1+σ/4) {i j:ℕ} (hi:i < n) (hj:j < n) (hne:i≠j):
    orbitPoint d (ψ ζ) 0 i≠orbitPoint d (ψ ζ) 0 j:=by
  by_cases hz:ζ=0
  · subst ζ
    have hh:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d (ψ 0)) (x:=(0:ℂ))
    rw [h0.2] at hh
    exact fun he=>hne (hh hi hj he)
  · exact fun he=>hne (h41 ζ hζ hz (show i∈Iic (2*n) from show i≤2*n by omega)
      (show j∈Iic (2*n) from show j≤2*n by omega) he)

/-- Uniform logarithmic control of the actual quotient on each fixed
unit chart: constants depend on d and the common collar only. -/
theorem actual_satellite_quotient_log {d:ℕ} (hd:2 ≤ d) {σ:ℝ} (hσ:0 < σ) (hσ1:σ ≤ 1/2):
    ∃ C:ℝ,0 < C ∧ ∀ p k:ℕ,2 ≤ k → ∀ cPar cChild:ℂ,
      cPar∈attractingPeriodLocus d p → cChild∈attractingPeriodLocus d (p*k) → ∀ APar:HyperbolicMultiplierChart d p cPar,
      ∀ AChild:HyperbolicMultiplierChart d (p*k) cChild,
      ∀ ψp ψ:ℂ → ℂ,
      AnalyticOnNhd ℂ ψp (ball (0:ℂ) (1+σ)) → EqOn ψp APar.ψ (ball 0 1) → AnalyticOnNhd ℂ ψ (ball (0:ℂ) (1+σ)) → EqOn ψ AChild.ψ (ball 0 1) → ∀ ξ:ℂ,‖ξ‖=1 → IsPrimitiveRoot (ξ^(d-1)) k → ψ 1=ψp ξ → (∀ w:ℂ,‖w‖ < 1+σ/4 → w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (2*(p*k)))) → (∃ i,0 < i ∧ i < p*k ∧ (closure (fatouComponent d AChild.center 0)∩
        closure (fatouComponent d AChild.center (orbitPoint d AChild.center 0 i))).Nonempty) → ∀ ζ:ℂ,‖ζ‖ ≤ 1 → W d p k ψ ζ≠0 ∧ |Real.log ‖W d p k ψ ζ‖| ≤ C*(1+Real.log k):=by
  classical
  obtain ⟨e,he,he1,hSample⟩:=actual_near_root_attracting_sample hd hσ (show 0 < σ/8 by positivity)
  let B:=max 1 (256*(d:ℝ)^4/e^4*(4*(d:ℝ)+1))
  have hB:1 ≤ B:=le_max_left _ _
  have hB0:0 < B:=lt_of_lt_of_le zero_lt_one hB
  have hS:=GeneralMultibrot.ElementarySchottkyConsequences.schottky
  obtain ⟨Λ,hΛ,hAlong⟩:=along hS (σ/16) (1+σ/8) (by positivity)
  obtain ⟨M,hM,hOmit⟩:=omit_bound hS (R':=1+3*σ/16) (R:=1+σ/4) (by positivity) (by linarith)
  obtain ⟨T,hT,hHarnack⟩:=harnack_log (R:=1+3*σ/16) (ρ:=1) (by positivity) (by linarith)
  let D:=Λ*(1+Real.log B+8)
  have hD:0 < D:=mul_pos (lt_of_lt_of_le zero_lt_one hΛ) (by linarith [Real.log_nonneg hB])
  let M':=max 2 (M+1)
  have hM':0 < M':=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hM'M:M < M':=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let L:=Real.log (128*d:ℝ)+D
  have hL:0 < L:=by
    have hdR:(2:ℝ) ≤ d:=by exact_mod_cast hd
    dsimp [L];linarith [Real.log_nonneg (show 1 ≤ 128*(d:ℝ) by linarith)]
  let K:=Real.log M'+L
  have hK:0 < K:=by dsimp [K];linarith [Real.log_nonneg (show 1 ≤ M' from (by norm_num:1 ≤ (2:ℝ)).trans (le_max_left _ _))]
  refine ⟨T*K+Real.log M',by
    have hh:0 ≤ Real.log M':=Real.log_nonneg ((by norm_num:1 ≤ (2:ℝ)).trans (le_max_left _ _))
    linarith [mul_pos hT hK],?_⟩
  intro p k hk cPar cChild hcPar hcChild Ap Ac ψp ψ hp hEp hψ hE ξ hξ hPrim hAtt h41 hTouch ζ hζ
  let n:=p*k
  have hp0:0 < p:=Ap.center_exact.1
  have hn:0 < n:=Ac.center_exact.1
  have hpn:p < n:=by dsimp [n];nlinarith
  have hz0:ψ 0=Ac.center:=(hE (mem_ball_self one_pos)).trans Ac.ψ_zero
  have hC0:IsCenter d (ψ 0) n:=by rw [hz0];exact Ac.center_exact
  have hPne:∀ w∈ball (0:ℂ) (1+σ/4),∀ i:ℕ,0 < i → i < n → orbitPoint d (ψ w) 0 i≠0:=by
    intro w hw i hi hin
    have h:=distinct_marks hC0 h41 (mem_ball_zero_iff.1 hw) hin hn hi.ne'
    exact h
  have hVne:=actual_V_nonzero hd hcChild Ac hE hσ h41
  have hWd:DifferentiableOn ℂ (W d p k ψ) (ball (0:ℂ) (1+σ/4)):=
    ((V_analytic hψ).differentiableOn.mono (ball_subset_ball (by linarith))).div
    ((differentiable_criticalOrbit d p).comp_differentiableOn (hψ.differentiableOn.mono (ball_subset_ball (by linarith))))
    (fun w hw=>hPne w hw p hp0 hpn)
  have hWne:∀ w∈ball (0:ℂ) (1+σ/4),W d p k ψ w≠0:=fun w hw=>div_ne_zero (hVne w hw) (hPne w hw p hp0 hpn)
  have hNumer0:orbitPoint d (ψ 0) 0 n=0:=hC0.periodic.2
  let q:ℂ → ℂ:=fun w=>orbitPoint d (ψ w) 0 n/orbitPoint d (ψ w) 0 p
  have hQd:DifferentiableOn ℂ q (ball (0:ℂ) (1+σ/4)):=
    ((differentiable_criticalOrbit d n).comp_differentiableOn (hψ.differentiableOn.mono (ball_subset_ball (by linarith)))).div
    ((differentiable_criticalOrbit d p).comp_differentiableOn (hψ.differentiableOn.mono (ball_subset_ball (by linarith))))
    (fun w hw=>hPne w hw p hp0 hpn)
  have hQ0:q 0=0:=by change orbitPoint d (ψ 0) 0 n/orbitPoint d (ψ 0) 0 p=0;rw [hNumer0,zero_div]
  have hQne:∀ w∈ball (0:ℂ) (1+σ/4),w≠0 → q w≠0:=by
    intro w hw h0
    apply div_ne_zero _ (hPne w hw p hp0 hpn)
    intro h
    exact hn.ne' (h41 w (mem_ball_zero_iff.1 hw) h0 (by omega:n ≤ 2*n) (by omega:0 ≤ 2*n) h)
  have hQone:∀ w∈ball (0:ℂ) (1+σ/4),q w≠1:=by
    intro w hw
    by_cases h:w=0
    · subst w;rw [hQ0];exact zero_ne_one
    · intro heq
      have he:= (div_eq_one_iff_eq (hPne w hw p hp0 hpn)).1 heq
      exact hpn.ne' (h41 w (mem_ball_zero_iff.1 hw) h (by omega:n ≤ 2*n) (by omega:p ≤ 2*n) he)
  have hQbound:=hOmit q hQd hQ0 hQne hQone
  have hUpper0:∀ w∈ball (0:ℂ) (1+3*σ/16),w≠0 → ‖W d p k ψ w‖ ≤ M:=by
    intro w hw hw0
    have h:=hQbound w hw
    have he:W d p k ψ w=q w/w:=by
      unfold W q
      rw [V_of_ne hC0 hw0]
      change orbitPoint d (ψ w) 0 n/w/orbitPoint d (ψ w) 0 p=
        orbitPoint d (ψ w) 0 n/orbitPoint d (ψ w) 0 p/w
      ring
    rw [he,norm_div,div_le_iff₀ (norm_pos_iff.2 hw0)]
    exact h
  have hUpper:∀ w∈ball (0:ℂ) (1+3*σ/16),‖W d p k ψ w‖ ≤ M:=by
    intro w hw
    by_cases h:w=0
    · subst w
      have hcont:ContinuousAt (fun w=>‖W d p k ψ w‖) 0:=
        (hWd.differentiableAt (ball_mem_nhds (0:ℂ) (by positivity))).continuousAt.norm
      exact le_of_tendsto (hcont.tendsto.mono_left (show 𝓝[≠](0:ℂ) ≤ 𝓝 (0:ℂ) from nhdsWithin_le_nhds)) (by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) (by positivity:0 < 1+3*σ/16)),self_mem_nhdsWithin] with w hw hw0
        exact hUpper0 w hw hw0)
    · exact hUpper0 w hw h
  obtain ⟨w,z,hw,hz,hm⟩:=hSample p k hk cPar cChild hcPar hcChild Ap Ac ψp ψ
    (hp.continuousOn.mono (closedBall_subset_ball (by linarith))) hEp
    (hψ.continuousOn.mono (closedBall_subset_ball (by linarith))) hE ξ hξ hPrim hAtt ψ hψ hE
  have hwr:‖w‖ ≤ 1+σ/8:=by
    have hh:=norm_add_le (w-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    linarith
  have hkR:(2:ℝ) ≤ k:=by exact_mod_cast hk
  have hkL:0 ≤ Real.log (k:ℝ):=Real.log_nonneg (by linarith)
  have hRat:=actual_attracting_basin_ratio hd hk hz he he1 hm
  obtain ⟨G⟩:=actual_marked_phase_family hd Ac.center_exact
  obtain ⟨i,hi,hin,hiNear⟩:=actual_center_contact_near_mark hd Ac.center_exact G hTouch
  have hPC0:orbitPoint d (ψ 0) 0 p≠0:=hPne 0 (mem_ball_self (by positivity)) p hp0 hpn
  have hIC0:orbitPoint d (ψ 0) 0 i≠0:=hPne 0 (mem_ball_self (by positivity)) i hi hin
  have hLogCenter:Real.log (‖orbitPoint d (ψ 0) 0 p‖/‖orbitPoint d (ψ 0) 0 i‖) ≤ D*(1+Real.log k):=by
    by_cases hie:i=p
    · rw [hie,div_self (norm_ne_zero_iff.2 hPC0),Real.log_one]
      positivity
    · let g:ℂ → ℂ:=fun a=>orbitPoint d (ψ a) 0 p/orbitPoint d (ψ a) 0 i
      have hAlongData:∀ x∈segment ℝ w 0,DifferentiableOn ℂ g (ball x (σ/16)) ∧ ∀ a∈ball x (σ/16),g a≠0 ∧ g a≠1:=by
        intro x hx
        have hx₀:‖x‖ ≤ 1+σ/8:=
          mem_closedBall_zero_iff.1 ((convex_closedBall (0:ℂ) (1+σ/8)).segment_subset
            (mem_closedBall_zero_iff.2 hwr) (mem_closedBall_self (by positivity)) hx)
        have hsub:ball x (σ/16)⊆ball (0:ℂ) (1+σ/4):=by
          intro a ha
          have hh:=norm_add_le (a-x) x
          rw [sub_add_cancel] at hh
          exact mem_ball_zero_iff.2 (by linarith [mem_ball_iff_norm.1 ha])
        refine ⟨((differentiable_criticalOrbit d p).comp_differentiableOn (hψ.differentiableOn.mono (hsub.trans (ball_subset_ball (by linarith))))).div
          ((differentiable_criticalOrbit d i).comp_differentiableOn (hψ.differentiableOn.mono (hsub.trans (ball_subset_ball (by linarith)))))
          (fun a ha=>hPne a (hsub ha) i hi hin),?_⟩
        intro a ha
        have hpne:=hPne a (hsub ha) p hp0 hpn
        have hine:=hPne a (hsub ha) i hi hin
        exact ⟨div_ne_zero hpne hine,fun he=>distinct_marks hC0 h41 (mem_ball_zero_iff.1 (hsub ha)) hpn hin (Ne.symm hie)
          ((div_eq_one_iff_eq hine).1 he)⟩
      have hDw:‖g w‖ ≤ B*(k:ℝ)^8:=by
        rw [norm_div,div_le_iff₀ (norm_pos_iff.2 (hPne w (mem_ball_zero_iff.2 (by linarith)) i hi hin))]
        exact (hRat i hi).trans (by
          gcongr
          exact le_max_right _ _)
      have hgw:0 < ‖g w‖:=norm_pos_iff.2 ((hAlongData w (left_mem_segment ℝ w 0)).2 w (mem_ball_self (by positivity))).1
      have hLg:=Real.log_le_log hgw hDw
      rw [Real.log_mul hB0.ne' (by positivity),Real.log_pow] at hLg
      have hPg:P (g w) ≤ 1+Real.log B+8*Real.log (k:ℝ):=by
        unfold P
        have hlogB:=Real.log_nonneg hB
        have hh: max 0 (Real.log ‖g w‖)≤Real.log B+8*Real.log (k:ℝ):=
          max_le (by linarith) (by norm_num at hLg; exact hLg)
        linarith
      have hCmp:=hAlong g w 0 (by simpa [norm_neg] using hwr) hAlongData
      rw [←norm_div]
      change Real.log ‖g 0‖ ≤ _
      calc
        _ ≤ P (g 0):=log_le_P _
        _ ≤ Λ*P (g w):=hCmp
        _ ≤ Λ*(1+Real.log B+8*Real.log (k:ℝ)):=mul_le_mul_of_nonneg_left hPg (by linarith)
        _ ≤ D*(1+Real.log k):=by
          have hBLog:=Real.log_nonneg hB
          have hh:1+Real.log B+8*Real.log (k:ℝ)≤(1+Real.log B+8)*(1+Real.log (k:ℝ)):=by
            nlinarith [mul_nonneg hBLog hkL]
          exact (mul_le_mul_of_nonneg_left hh (show 0≤Λ by linarith)).trans_eq (by dsimp [D];ring)
  have hVScale:=actual_center_V_radius_power hd hcChild Ac G
  rw [←V_eq_at_center Ac hE] at hVScale
  have hVr:‖deriv (G.H 0) 0‖ ≤ (d:ℝ)*‖V d n ψ 0‖:=by
    have hpow:‖deriv (G.H 0) 0‖^(d-1) ≤ ((d:ℝ)*‖V d n ψ 0‖)^(d-1):=by
      rw [hVScale.symm,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤d by exact_mod_cast (show 1≤d by omega)) (show 1≤d-1 by omega)
    exact le_of_pow_le_pow_left₀ (by omega:d-1≠0) (by positivity) hpow
  have hIV:‖orbitPoint d (ψ 0) 0 i‖ ≤ 128*(d:ℝ)*‖V d n ψ 0‖:=by
    rw [hz0]
    exact hiNear.le.trans (by nlinarith [mul_le_mul_of_nonneg_left hVr (by norm_num:0 ≤ (128:ℝ))])
  have hV0:0 < ‖V d n ψ 0‖:=norm_pos_iff.2 (hVne 0 (mem_ball_self (by positivity)))
  have hPC:0 < ‖orbitPoint d (ψ 0) 0 p‖:=norm_pos_iff.2 hPC0
  have hIC:0 < ‖orbitPoint d (ψ 0) 0 i‖:=norm_pos_iff.2 hIC0
  have hwd0:Real.log (‖W d p k ψ 0‖)≥ -L*(1+Real.log k):=by
    have hL0:=Real.log_le_log hIC hIV
    rw [Real.log_mul (by positivity:(128*(d:ℝ))≠0) hV0.ne'] at hL0
    rw [Real.log_div hPC.ne' hIC.ne'] at hLogCenter
    unfold W;rw [norm_div,Real.log_div hV0.ne' hPC.ne']
    change Real.log ‖V d n ψ 0‖-Real.log ‖criticalOrbit d (ψ 0) p‖≥_
    change Real.log ‖criticalOrbit d (ψ 0) p‖-Real.log ‖criticalOrbit d (ψ 0) i‖≤D*(1+Real.log (k:ℝ)) at hLogCenter
    change Real.log ‖criticalOrbit d (ψ 0) i‖≤Real.log (128*(d:ℝ))+Real.log ‖V d n ψ 0‖ at hL0
    have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
    have hlogd:0≤Real.log (128*(d:ℝ)):=Real.log_nonneg (by linarith)
    calc
      _≥ -(Real.log (128*(d:ℝ))+D*(1+Real.log (k:ℝ))):=by linarith only [hLogCenter,hL0]
      _≥ -L*(1+Real.log (k:ℝ)):=by dsimp [L];nlinarith only [mul_nonneg hlogd hkL]
  have hζB:ζ∈ball (0:ℂ) (1+σ/4):=mem_ball_zero_iff.2 (by linarith)
  refine ⟨hWne ζ hζB,?_⟩
  have hH:=hHarnack (W d p k ψ) M' hM'
    (hWd.mono (ball_subset_ball (by linarith)))
    (fun u hu=>⟨hWne u (ball_subset_ball (by linarith) hu),(hUpper u hu).trans_lt hM'M⟩)
    ζ 0 hζ (by simp) (Or.inr rfl)
  have hWζ:0 < ‖W d p k ψ ζ‖:=norm_pos_iff.2 (hWne ζ hζB)
  have hW0:0 < ‖W d p k ψ 0‖:=norm_pos_iff.2 (hWne 0 (mem_ball_self (by positivity)))
  rw [Real.log_div hM'.ne' hWζ.ne',Real.log_div hM'.ne' hW0.ne'] at hH
  have hMLog:0 ≤ Real.log M':=Real.log_nonneg ((by norm_num:1 ≤ (2:ℝ)).trans (le_max_left _ _))
  have hTBound:T*(Real.log M'-Real.log ‖W d p k ψ 0‖) ≤ T*K*(1+Real.log k):=by
    have h0:Real.log M'-Real.log ‖W d p k ψ 0‖≤K*(1+Real.log (k:ℝ)):=by
      dsimp [K]
      nlinarith [mul_nonneg hMLog hkL]
    exact (mul_le_mul_of_nonneg_left h0 hT.le).trans_eq (by ring)
  have hUpperLog:Real.log ‖W d p k ψ ζ‖ ≤ Real.log M':=
    Real.log_le_log hWζ ((hUpper ζ (mem_ball_zero_iff.2 (by linarith))).trans hM'M.le)
  rw [abs_le]
  constructor <;> nlinarith [hH.trans hTBound,mul_nonneg hMLog hkL,
    mul_nonneg (show 0 ≤ T*K by positivity) hkL]

end GeneralMultibrot.UnboundedDelayWW
