/- General-degree normalized record split. Only distance from the
*designated* normalized root ζ=1 enters the hard branch, not distance
of ζ^(d−1) from multiplier 1. The same local analytic multiplier inverse
is available at ordinary attachments near any inactive co-root. -/
module
public import GeneralMultibrot.UnboundedUniformCollarComplete
public import GeneralMultibrot.UnboundedCopyAttachmentChart
public import GeneralMultibrot.UnboundedQuantitative
public import GeneralMultibrot.UnboundedSiblingPositiveRotation
public import GeneralMultibrot.UnboundedFirstVariation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open ActualDynamicalRayOrder ActualCoLandingPeriod UnboundedSiblingPositiveRotation
open UnboundedUniformCollarComplete UnboundedCopyAttachmentChart UnboundedQuantitative
set_option maxHeartbeats 2400000

/-- The signed normalized-root angle, calibrated without a co-root rotation. -/
lemma actual_signed_root_angle {d:ℕ}(hd:2≤d){ζ:ℂ}(hζ:‖ζ‖=1)(hNear:‖ζ-1‖≤1/2):
    ∃ τ:ℝ,ζ=phaseAngle (τ/((d-1:ℕ):ℝ))∧ζ^(d-1)=phaseAngle τ∧
      |τ|≤((d-1:ℕ):ℝ)*‖ζ-1‖:=by
  have hd0:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
  let τ:=((d-1:ℕ):ℝ)*arg ζ/(2*Real.pi)
  have he:τ/((d-1:ℕ):ℝ)=arg ζ/(2*Real.pi):=by dsimp [τ];field_simp [hd0.ne',Real.pi_ne_zero]
  have hPhase:ζ=phaseAngle (τ/((d-1:ℕ):ℝ)):=by rw [he];exact (phase_arg_unit hζ).symm
  have hPower:ζ^(d-1)=phaseAngle τ:=by rw [hPhase,←phaseAngle_pow];congr 1;field_simp [hd0.ne']
  have hLog:‖log ζ‖≤2*‖ζ-1‖:=by
    let u:=ζ-1
    have hu:‖u‖<1:=lt_of_le_of_lt hNear (by norm_num)
    have h:=norm_log_one_add_sub_self_le hu
    have hInv:(1-‖u‖)⁻¹≤2:=by rw [inv_le_comm₀ (by linarith) (by norm_num)];linarith
    have h2:‖u‖^2*(1-‖u‖)⁻¹/2≤‖u‖^2:=by nlinarith [sq_nonneg ‖u‖]
    have h3:‖log (1+u)-u‖≤‖u‖^2:=h.trans h2
    have h4:=norm_sub_le (log (1+u)-u) (-u)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h4
    have h5:‖u‖^2≤‖u‖:=by nlinarith [mul_nonneg (norm_nonneg u) (show 0≤1-‖u‖ by linarith)]
    have hζu:1+u=ζ:=by dsimp [u];ring
    rw [hζu] at h3 h4
    change ‖log ζ‖≤2*‖u‖
    linarith
  have hArg:|arg ζ|≤2*‖ζ-1‖:=by rw [←Complex.log_im];exact (abs_im_le_norm _).trans hLog
  have hBound:|τ|≤((d-1:ℕ):ℝ)*‖ζ-1‖:=by
    unfold τ
    rw [abs_div,abs_mul,abs_of_pos hd0,abs_of_pos (by positivity:0<2*Real.pi),div_le_iff₀ (by positivity)]
    have h:=mul_le_mul_of_nonneg_left hArg hd0.le
    nlinarith [mul_nonneg (mul_nonneg hd0.le (norm_nonneg (ζ-1))) (show 0≤Real.pi-1 by linarith [Real.pi_gt_three])]
  exact ⟨τ,hPhase,hPower,hBound⟩

/-- Every other co-root of the normalized multiplier parameter is
uniformly separated from the designated ζ=1. -/
theorem actual_other_coroot_designated_separation {d:ℕ}(hd:2≤d):
    ∃ δ:ℝ,0<δ∧∀ ζ:ℂ,‖ζ‖=1→ζ^(d-1)=1→ζ≠1→δ≤‖ζ-1‖:=by
  let δ:=min (1/2:ℝ) (1/(2*((d-1:ℕ):ℝ)))
  have hd0:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
  refine ⟨δ,lt_min (by norm_num) (by positivity),?_⟩
  intro ζ hζ hPower hne
  by_contra! h
  obtain ⟨τ,hτ,hPhase,hBound⟩:=actual_signed_root_angle hd hζ (h.le.trans (min_le_left _ _))
  have hSmall:|τ|<1:=by
    have h1:‖ζ-1‖<1/(2*((d-1:ℕ):ℝ)):=h.trans_le (min_le_right _ _)
    have h2:=mul_lt_mul_of_pos_left h1 hd0
    have h3:((d-1:ℕ):ℝ)*(1/(2*((d-1:ℕ):ℝ)))=1/2:=by field_simp
    rw [h3] at h2
    linarith
  have hP:phaseAngle τ=phaseAngle 0:=by rw [←hPhase,hPower];simp [phaseAngle]
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hP
  have hj1:(-1:ℤ)<j:=by exact_mod_cast (show (-1:ℝ)<(j:ℝ) by linarith [(abs_lt.1 hSmall).1])
  have hj2:j<1:=by exact_mod_cast (show (j:ℝ)<(1:ℝ) by linarith [(abs_lt.1 hSmall).2])
  have hj0:j=0:=by omega
  have hτ0:τ=0:=by rw [hj,hj0];norm_num
  apply hne
  simpa [hτ0,phaseAngle] using hτ

/-- Exact ordinary-versus-hard branch classification at record Q, with
q=floor(Q^(θ/2)). In the last branch, a negative signed angle is the
conjugate of the positive model (not an alternate co-root). -/
theorem actual_normalized_record_split {d:ℕ}(hd:2≤d){b θ:ℝ}(hθ:0<θ)(hb:θ<b):
    ∃ Q₀:ℕ,∀ Q m:ℕ,Q₀≤Q→2≤Q→∀ ζ:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) Q→
      ((Q:ℝ)^(-b)≤‖ζ-1‖) ∨
      (‖ζ-1‖<(Q:ℝ)^(-b)∧(m:ℝ)≤(Q:ℝ)^θ) ∨
      (‖ζ-1‖<(Q:ℝ)^(-b)∧(Q:ℝ)^θ<(m:ℝ)∧
        let q:=⌊(Q:ℝ)^(θ/2)⌋₊
        2≤q∧q^2≤m∧∃ τ:ℝ,0 < |τ| ∧ |τ| ≤(Q:ℝ)^(-θ)∧
          ζ=phaseAngle (τ/((d-1:ℕ):ℝ))∧ζ^(d-1)=phaseAngle τ∧
          (0 < τ ∨ (0 < -τ ∧ (starRingEnd ℂ) ζ=phaseAngle ((-τ)/((d-1:ℕ):ℝ))))) := by
  obtain ⟨N₁,hN₁⟩:=eventual_rpow_strict_comparison (K:=2) (α:=0) (β:=b) (by linarith)
  obtain ⟨N₂,hN₂⟩:=eventual_rpow_strict_comparison (K:=((d-1:ℕ):ℝ)) (α:=θ) (β:=b) hb
  obtain ⟨N₃,hN₃⟩:=sibling_floor_cutoff θ hθ
  let Q₀:=max N₁ (max N₂ N₃)
  refine ⟨Q₀,?_⟩
  intro Q m hQ hQ2 ζ hζ hPrim
  by_cases hFar:(Q:ℝ)^(-b)≤‖ζ-1‖
  · exact Or.inl hFar
  have hNear:‖ζ-1‖<(Q:ℝ)^(-b):=lt_of_not_ge hFar
  by_cases hSmall:(m:ℝ)≤(Q:ℝ)^θ
  · exact Or.inr (Or.inl ⟨hNear,hSmall⟩)
  have hBig:(Q:ℝ)^θ<(m:ℝ):=lt_of_not_ge hSmall
  have hQ1:N₁≤Q:=(le_max_left _ _).trans hQ
  have hHalf:(Q:ℝ)^(-b)<1/2:=by have h:=hN₁ Q hQ1;rw [neg_zero,Real.rpow_zero] at h;linarith
  obtain ⟨τ,hPhase,hPower,hBound⟩:=actual_signed_root_angle hd hζ (hNear.le.trans hHalf.le)
  have hτ0:τ≠0:=by
    intro h
    have he:ζ^(d-1)=1:=by rw [hPower,h];simp [phaseAngle]
    have hh:Q∣1:=(hPrim.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    have := Nat.le_of_dvd (by norm_num:0<1) hh
    omega
  have hQ0:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  let q:=⌊(Q:ℝ)^(θ/2)⌋₊
  have hQ3:N₃≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  have hq2:2≤q:=Nat.le_floor (hN₃ Q hQ3)
  have hqB:(q:ℝ)^2≤(Q:ℝ)^θ:=by
    have hh:=Nat.floor_le (show 0≤(Q:ℝ)^(θ/2) by positivity)
    have h2:=pow_le_pow_left₀ (show 0≤(q:ℝ) by positivity) hh 2
    have he:((Q:ℝ)^(θ/2))^2=(Q:ℝ)^θ:=by rw [←Real.rpow_natCast,←Real.rpow_mul hQ0.le];congr 1;ring
    exact h2.trans_eq he
  have hqm:q^2≤m:=by exact_mod_cast (hqB.trans hBig.le)
  have hQ2':N₂≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hτB:|τ|≤(Q:ℝ)^(-θ):=
    hBound.trans ((mul_le_mul_of_nonneg_left hNear.le (by positivity)).trans (hN₂ Q hQ2').le)
  refine Or.inr (Or.inr ⟨hNear,hBig,hq2,hqm,τ,abs_pos.2 hτ0,hτB,hPhase,hPower,?_⟩)
  rcases lt_or_gt_of_ne hτ0 with hneg|hpos
  · right
    refine ⟨by linarith,?_⟩
    rw [hPhase]
    unfold phaseAngle
    rw [←Complex.exp_conj]
    congr 1
    simp [mul_assoc,Complex.ofReal_mul,Complex.ofReal_div]
    simp only [map_ofNat]
    ring
  · exact Or.inl hpos

/-- A single uniform *analytic* inverse chart of the true multiplier
at every actual primitive attachment, near an inactive co-root as well
as away from multiplier 1. No unjustified global injectivity assertion. -/
theorem actual_uniform_attachment_chart_all_coroots {d:ℕ}(hd:2≤d):
    ∃ R M:ℝ,0<R∧0<M∧∀ p:ℕ,∀ c:ℂ,c∈attractingPeriodLocus d p→
      ∀ A:HyperbolicMultiplierChart d p c,∀ F:ℂ→ℂ,
      ContinuousOn F (closedBall 0 1)→EqOn F A.ψ (ball 0 1)→
      ∀ ζ:ℂ,‖ζ‖=1→ζ^(d-1)≠1→
      let a:=F ζ
      let ξ:=ζ^(d-1)
      ∃ z:ℂ,ExactPeriodicPoint d a z p∧cycleMultiplier d a z p=ξ∧
        ∃ γ P:ℂ→ℂ,γ a=z∧AnalyticAt ℂ γ a∧
          (∀ᶠ c in 𝓝 a,ExactPeriodicPoint d c (γ c) p)∧
          AnalyticOnNhd ℂ P (ball ξ R)∧P ξ=a∧
          (∀ w∈ball ξ R,‖deriv P w‖≤M*‖deriv A.ψ 0‖)∧
          (P∘(fun c=>cycleMultiplier d c (γ c) p))=ᶠ[𝓝 a] id:=by
  obtain ⟨ε,C,hε,hC,hCollar⟩:=actual_uniform_regular_component_collar hd
  let s:=ε/2
  let L:ℝ:=(2:ℝ)^((d-1)-1)
  let R:=min (1/2:ℝ) (s/L)
  let M:=4*C/ε*L
  have hL:0<L:=by dsimp [L];positivity
  have hs:0<s:=by dsimp [s];positivity
  have hR:0<R:=lt_min (by norm_num) (div_pos hs hL)
  have hR2:R≤1/2:=min_le_left _ _
  have hRS:L*R≤s:=by have h:=min_le_right (1/2:ℝ) (s/L);rw [le_div_iff₀ hL] at h;nlinarith
  have hM:0<M:=by dsimp [M];positivity
  refine ⟨R,M,hR,hM,?_⟩
  intro p c hc A F hF hEq ζ hζ hPrim
  obtain ⟨Ψ,hΨ,hΨEq,hB,hDer,hDiam,hCrit⟩:=hCollar p c hc A
  have hSub:ball ζ s⊆ball (0:ℂ) (1+ε):=by
    intro w hw
    have hw1:=mem_ball_iff_norm.1 hw
    apply mem_ball_zero_iff.2
    have he:=norm_sub_le (w-ζ) (-ζ)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hζ] at he
    dsimp [s] at hw1;linarith
  have hD:∀ w∈ball ζ s,‖deriv Ψ w‖≤(4*C/ε)*‖deriv A.ψ 0‖:=by
    intro w hw;apply hDer
    have h:=mem_ball_iff_norm.1 hw
    have he:=norm_sub_le (w-ζ) (-ζ)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,hζ] at he
    dsimp [s] at h;linarith
  obtain ⟨z,hz,hμ,γ,P,hγz,hγ,hΓ,hP,hP0,hPD,hInv⟩:=actual_attachment_local_multiplier_chart hd hc A hF hEq hζ hPrim hR hR2 hRS
    (by positivity : 0≤(4*C/ε)*‖deriv A.ψ 0‖) (hΨ.mono hSub) (hΨEq.mono inter_subset_right) hD
  exact ⟨z,hz,hμ,γ,P,hγz,hγ,hΓ,hP,hP0,fun w hw=>(hPD w hw).trans_eq (by dsimp [M,L];ring),hInv⟩

end GeneralMultibrot.ActualSibling21
