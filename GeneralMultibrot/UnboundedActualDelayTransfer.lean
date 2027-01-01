/- Actual Section 8.4 radius-delay transfer across a genuine satellite
attachment, using the same physical log Böttcher coordinate. -/
module
public import GeneralMultibrot.UnboundedDelayWW
public import GeneralMultibrot.UnboundedActualCenterDelayModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterDelayModel
open GeneralMultibrot.UnboundedDelayWW GeneralMultibrot.UnboundedDelayMotionCompare
open GeneralMultibrot.UnboundedDelaySchottky GeneralMultibrot.UnboundedCenterVRadius
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.UnboundedActualDelayTransfer
set_option maxHeartbeats 2200000

lemma center_V_bounds {d n:ℕ} (hd:2 ≤ d) {c:ℂ} (hc:c∈attractingPeriodLocus d n)
    (A:HyperbolicMultiplierChart d n c) (M:Data d n A.center)
    {ψ:ℂ → ℂ} (hEq:EqOn ψ A.ψ (ball (0:ℂ) 1)):
    ‖V d n ψ 0‖ ≤ M.r 0 ∧ M.r 0 ≤ (d:ℝ)*‖V d n ψ 0‖:=by
  have h:=actual_center_V_radius_power hd hc A M.G
  rw [←V_eq_at_center A hEq] at h
  change (d:ℝ)*‖V d n ψ 0‖^(d-1)=(M.r 0)^(d-1) at h
  have hn:d-1≠0:=by omega
  have hdR:(1:ℝ) ≤ d:=by exact_mod_cast (show 1 ≤ d by omega)
  constructor
  · apply le_of_pow_le_pow_left₀ hn (M.r_pos A.center_exact.1).le
    rw [←h]
    exact le_mul_of_one_le_left (by positivity) hdR
  · apply le_of_pow_le_pow_left₀ hn (by positivity)
    rw [←h,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [pow_one] using (pow_le_pow_right₀ hdR (show 1 ≤ d-1 by omega))

/-- Physical radius transfer in one satellite step. The only
quantitative chart inputs here are actual uniform L4.1 and the
genuine normalized attachment, both separately constructed. -/
theorem actual_delay_transfer {d:ℕ} (hd:2 ≤ d) {σ:ℝ} (hσ:0 < σ) (hσ1:σ ≤ 1/2):
    ∃ C:ℝ,∃ E:ℕ,1 ≤ C ∧ ∀ p k:ℕ,2 ≤ k → ∀ cPar cChild:ℂ,
      ∀ (hcPar:cPar∈attractingPeriodLocus d p) (hcChild:cChild∈attractingPeriodLocus d (p*k)),
      ∀ (Ap:HyperbolicMultiplierChart d p cPar) (Ac:HyperbolicMultiplierChart d (p*k) cChild),
      ∀ ψp ψ:ℂ → ℂ,
      AnalyticOnNhd ℂ ψp (ball (0:ℂ) (1+σ)) → EqOn ψp Ap.ψ (ball 0 1) → AnalyticOnNhd ℂ ψ (ball (0:ℂ) (1+σ)) → EqOn ψ Ac.ψ (ball 0 1) → ∀ ξ:ℂ,‖ξ‖=1 → IsPrimitiveRoot (ξ^(d-1)) k → ψ 1=ψp ξ → (∀ j:ℕ,2 ≤ j → ∀ w:ℂ,‖w‖ < 1+σ/(j:ℝ)^2 → greenPotential d (ψp w) 0 < (d:ℝ)^(-((j*p:ℕ):ℝ)) ∧ (w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψp w) 0 i) (Iic (j*p)))) → (∀ j:ℕ,2 ≤ j → ∀ w:ℂ,‖w‖ < 1+σ/(j:ℝ)^2 → greenPotential d (ψ w) 0 < (d:ℝ)^(-((j*(p*k):ℕ):ℝ)) ∧ (w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (j*(p*k))))) → (∃ i:ℕ,0 < i ∧ i < p*k ∧ (closure (fatouComponent d Ac.center 0)∩
        closure (fatouComponent d Ac.center (orbitPoint d Ac.center 0 i))).Nonempty) → ∀ P:Data d p Ap.center,∀ H:Data d (p*k) Ac.center,
      H.ups ((P.delay hd Ap.center_exact:ℝ)*p) 0 ≤ C*((P.delay hd Ap.center_exact:ℝ)+2)^E*(1+Real.log k):=by
  obtain ⟨C,E,hC,hCmp⟩:=actual_motion_normalized_compare hd hσ hσ1
  obtain ⟨K,hK,hQ⟩:=actual_satellite_quotient_log hd hσ hσ1
  let B:=1+3*(d:ℝ)+Real.log C
  have hB:1 ≤ B:=by dsimp [B];linarith [Real.log_nonneg hC,show 0 ≤ (d:ℝ) by positivity]
  let C₀:=C*(C*B+K)+3
  have hC₀:1 ≤ C₀:=by dsimp [C₀];nlinarith [mul_pos (show 0 < C by linarith) (show 0 < C*B+K by positivity)]
  refine ⟨C₀,2*E,hC₀,?_⟩
  intro p k hk cPar cChild hcPar hcChild Ap Ac ψp ψ hψp hEp hψ hEq ξ hξ hPrim hAtt h41p h41 hTouch P H
  let τ:=P.delay hd Ap.center_exact
  let s:ℝ:=(τ:ℝ)*p
  let n:=p*k
  have hpn:p < n:=by
    have hp:=Ap.center_exact.1
    dsimp [n];nlinarith
  have hp0:=Ap.center_exact.1
  have hn:=Ac.center_exact.1
  have hτ:4 ≤ τ:=(P.delay_spec hd Ap.center_exact).1
  have hkR:(2:ℝ) ≤ k:=by exact_mod_cast hk
  have hkL:0 ≤ Real.log (k:ℝ):=Real.log_nonneg (by linarith)
  have hzP:ψp 0=Ap.center:=(hEp (mem_ball_self one_pos)).trans Ap.ψ_zero
  have hzH:ψ 0=Ac.center:=(hEq (mem_ball_self one_pos)).trans Ac.ψ_zero
  obtain ⟨y,hy,hyr⟩:=P.exterior hd Ap.center_exact
  obtain ⟨S,hS,hyS⟩:=actual_log_coordinate hd Ap.center_exact.mem_multibrotSet
    (show 0 < greenPotential d Ap.center y from by rw [hy];exact level_pos hd s)
  rw [hy] at hS
  have hS':S.re=level d s:=hS
  have hDepthp:(d:ℝ)^(-(((τ+2-1)*p:ℕ):ℝ)) ≤ S.re:=by
    rw [hS',level]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega))
    have h:τ*p ≤ (τ+2-1)*p:=Nat.mul_le_mul_right _ (by omega)
    dsimp [s]
    rw [←Nat.cast_mul]
    exact neg_le_neg (by exact_mod_cast h)
  have hDepth:(d:ℝ)^(-(((τ+2-1)*n:ℕ):ℝ)) ≤ S.re:=by
    apply le_trans _ hDepthp
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega))
    exact neg_le_neg (by exact_mod_cast Nat.mul_le_mul_left (τ+2-1) hpn.le)
  let gp:ℂ → ℂ:=fun ζ=>logRay d hd (ψp ζ) S/V d p ψp ζ
  let g:ℂ → ℂ:=fun ζ=>logRay d hd (ψ ζ) S/V d n ψ ζ
  obtain ⟨hP0,hpCmp⟩:=hCmp p cPar hcPar Ap ψp hψp hEp h41p (τ+2) (by omega) S hDepthp
  obtain ⟨hH0,hHCmp⟩:=hCmp n cChild hcChild Ac ψ hψ hEq h41 (τ+2) (by omega) S hDepth
  have hP0':1 ≤ C*‖gp 0‖:=hP0
  have hH0':1 ≤ C*‖g 0‖:=hH0
  let J:ℝ:=((τ+2:ℕ):ℝ)^E
  have hJ:1 ≤ J:=one_le_pow₀ (by push_cast;linarith [(Nat.cast_nonneg τ : (0:ℝ) ≤ τ)])
  have hParent:=center_V_bounds hd hcPar Ap P hEp
  have hChild:=center_V_bounds hd hcChild Ac H hEq
  have hNormp:0 < ‖gp 0‖:=by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ C by linarith) h]
  have hNorm:0 < ‖g 0‖:=by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ C by linarith) h]
  have hPV:0 < ‖V d p ψp 0‖:=by
    by_contra! h
    have h:=mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d:ℝ) by positivity) h
    linarith [P.r_pos hp0,hParent.2]
  have hGp:‖gp 0‖ ≤ 3*(d:ℝ):=by
    dsimp [gp];rw [hzP,hyS,norm_div,div_le_iff₀ hPV]
    exact hyr.trans (by nlinarith [hParent.2])
  have hLogP:Real.log ‖gp 0‖ ≤ 3*(d:ℝ):=(Real.log_le_sub_one_of_pos hNormp).trans (by linarith)
  have hLogP':-Real.log C ≤ Real.log ‖gp 0‖:=by
    have hh:=Real.log_nonneg hP0'
    rw [Real.log_mul (by linarith:C≠0) hNormp.ne'] at hh
    linarith
  have hUP:U (gp 0) ≤ B:=by
    unfold U B
    have hh:|Real.log ‖gp 0‖| ≤ 3*(d:ℝ)+Real.log C:=abs_le.2 ⟨by linarith,by linarith [Real.log_nonneg hC]⟩
    linarith
  have hQ41:∀ w:ℂ,‖w‖ < 1+σ/4 → w≠0 → InjOn (fun i:ℕ=>orbitPoint d (ψ w) 0 i) (Iic (2*n)):=by
    intro w hw h0
    apply (h41 2 (by norm_num) w (by norm_num at hw ⊢;exact hw)).2 h0
  obtain ⟨hWne,hW⟩:=hQ p k hk cPar cChild hcPar hcChild Ap Ac ψp ψ hψp hEp hψ hEq ξ hξ hPrim hAtt hQ41 hTouch 1 (by simp)
  have hRootP:V d p ψp ξ=orbitPoint d (ψ 1) 0 p/ξ:=by
    have hC:IsCenter d (ψp 0) p:=by rw [hzP];exact Ap.center_exact
    have hξ0:ξ≠0:=norm_pos_iff.1 (by rw [hξ];exact one_pos)
    rw [V_of_ne hC hξ0,←hAtt]
    rfl
  have hWp:orbitPoint d (ψ 1) 0 p≠0:=by
    intro h;apply hWne;unfold W;rw [h,div_zero]
  have hV1:V d n ψ 1≠0:=by
    intro h;apply hWne;unfold W;rw [h,zero_div]
  have hξ0:ξ≠0:=norm_pos_iff.1 (by rw [hξ];exact one_pos)
  have hRoot:g 1=gp ξ/(W d p k ψ 1*ξ):=by
    dsimp [g,gp]
    rw [hRootP,←hAtt]
    unfold W
    field_simp [hV1,hξ0,hWp]
    change logRay d hd (ψ 1) S=logRay d hd (ψ 1) S*V d n ψ 1/V d n ψ 1
    rw [mul_div_cancel_right₀ _ hV1]
  have hUroot:U (g 1) ≤ U (gp ξ)+K*(1+Real.log k):=by
    rw [hRoot]
    by_cases h:gp ξ=0
    · rw [h,zero_div]
      linarith [mul_nonneg hK.le (show 0 ≤ 1+Real.log (k:ℝ) by positivity)]
    · unfold U
      rw [norm_div,norm_mul,hξ,mul_one,Real.log_div (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 hWne)]
      linarith [abs_sub (Real.log ‖gp ξ‖) (Real.log ‖W d p k ψ 1‖)]
  have hU1:U (gp ξ) ≤ C*J*B:=(hpCmp ξ hξ).1.trans (by
    change C*J*U (gp 0) ≤ C*J*B
    gcongr)
  have hU0:U (g 0) ≤ C*(C*B+K)*J^2*(1+Real.log k):=by
    calc
      _ ≤ C*J*U (g 1):=(hHCmp 1 (by simp)).2
      _ ≤ C*J*(C*J*B+K*(1+Real.log k)):=mul_le_mul_of_nonneg_left (hUroot.trans (by linarith)) (by positivity)
      _ ≤ C*J*(C*J*B*(1+Real.log k)+K*J*(1+Real.log k)):=by
        have hl:1≤1+Real.log (k:ℝ):=by linarith
        have ha:C*J*B≤C*J*B*(1+Real.log k):=le_mul_of_one_le_right (by positivity) hl
        have hb:K*(1+Real.log k)≤K*J*(1+Real.log k):=mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hK.le hJ) (by linarith)
        exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
      _=_:=by ring
  have hGchild:greenPotential d Ac.center (logRay d hd Ac.center S)=level d s:=by
    rw [logRay_potential hd (by rw [greenPotential_zero_of_mem hd Ac.center_exact.mem_multibrotSet,hS'];exact level_pos hd s),hS']
  let A:=H.A s 0
  have hR:0 < H.R s 0:=H.R_pos _ _
  have hr:H.r 0>0:=H.r_pos hn
  have hRBound:H.R s 0 ≤ 4*‖logRay d hd Ac.center S‖:=by
    by_contra! he
    have hQ:=KoebeQuarter.quarter' one_pos A.φd A.φb.injOn
    have hA0:A.φ 0=0:=A.φ0
    have hm:logRay d hd Ac.center S∈ball (A.φ 0) (1*‖deriv A.φ 0‖/4):=by
      rw [hA0,one_mul,mem_ball_zero_iff]
      change ‖logRay d hd Ac.center S‖ < H.R s 0/4
      linarith
    rw [A.φb.image_eq] at hQ
    have hh:=hQ hm
    change greenPotential d Ac.center (logRay d hd Ac.center S) < level d s at hh
    rw [hGchild] at hh
    exact lt_irrefl _ hh
  have hPhys:‖logRay d hd Ac.center S‖=‖g 0‖*‖V d n ψ 0‖:=by
    have hv:0 < ‖V d n ψ 0‖:=by
      by_contra! h
      exact not_le_of_gt hr (hChild.2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
    dsimp [g];rw [hzH,norm_div,div_mul_cancel₀ _ hv.ne']
  have hUps:H.ups s 0 ≤ U (g 0)+2:=by
    unfold Data.ups U
    have hh:=Real.log_le_log (div_pos hR hr) (show H.R s 0/H.r 0 ≤ 4*‖g 0‖ by
      rw [div_le_iff₀ hr]
      rw [hPhys] at hRBound
      exact hRBound.trans (by nlinarith [mul_le_mul_of_nonneg_left hChild.1 (show 0 ≤ 4*‖g 0‖ by positivity)]))
    rw [Real.log_mul (by norm_num: (4:ℝ)≠0) hNorm.ne'] at hh
    have h4:Real.log 4 ≤ 3:=(Real.log_le_sub_one_of_pos (by norm_num:0 < (4:ℝ))).trans (by norm_num)
    linarith [le_abs_self (Real.log ‖g 0‖)]
  have hJ2:1 ≤ J^2:=one_le_pow₀ hJ
  have hK1:1 ≤ 1+Real.log (k:ℝ):=by linarith
  have hBnd:1 ≤ J^2*(1+Real.log (k:ℝ)):=hJ2.trans (le_mul_of_one_le_right (by positivity) hK1)
  have hE:((τ:ℝ)+2)^(2*E)=J^2:=by dsimp [J];rw [Nat.cast_add,Nat.cast_ofNat,←pow_mul,mul_comm 2]
  change H.ups s 0 ≤ C₀*((τ:ℝ)+2)^(2*E)*(1+Real.log k)
  rw [hE]
  calc
    _ ≤ C*(C*B+K)*J^2*(1+Real.log k)+2:=hUps.trans (by linarith)
    _ ≤ _:=by dsimp [C₀];nlinarith [hBnd]

end GeneralMultibrot.UnboundedActualDelayTransfer
