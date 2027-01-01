/- Actual nonzero-model hybrid centralizer transport. Construct
one round zero-twist tower from its genuine exterior, eliminate
its finite deck on the actual base hybrid, then the SAME round
tower is valid for every connected moving model. No local
connectivity, no Julia measure assertion, no moving global
straightening convergence is invoked. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralizerRoundExtension
public import GeneralMultibrot.ActualPrimitiveExteriorLogDeckNormalize
public import GeneralMultibrot.ActualPrimitiveExteriorDeckElimination
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveCentralizerRoundExtension
open GeneralMultibrot.ActualPrimitiveExteriorLogFromQC
open GeneralMultibrot.ActualPrimitiveExteriorLogDeckNormalize
open GeneralMultibrot.ActualPrimitiveExteriorDeckElimination
open GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveCentralizerZeroTwistTower
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem actual_centralizer_zero_twist_round_tower
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)(hy0:y≠0)
    {C:ℂ≃ₜℂ}{βC:BeltramiCoeff}(hC:IsQCAnalytic C βC)
    (hC0:C 0=0)(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ C z)
    {η:ℝ}(hη:0<η)
    (hComm:∀z,greenPotential d y z<η→criticalIter d y (C z)=C (criticalIter d y z)):
    ∃ell t ρ:ℝ,∃G:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,∃K≥1,
      1<ell∧ell<t∧1<ρ∧
      (∀n,IsQCAnalytic (G n) (β n))∧(∀n,(β n).K≤K)∧
      (∀n w,‖w‖^(d^n)<ρ→G n w=w)∧
      (∀n w,ell<‖w‖→G n w=globalPhi d hd y (C (globalChi d hd y w)))∧
      (∀n w,‖w‖≤t→(G (n+1) w)^d=G n (w^d))∧
      (∀w,1<‖w‖→‖w‖≤t→ globalPhi d hd y (C (globalChi d hd y (w^d)))=
        (globalPhi d hd y (C (globalChi d hd y w)))^d):=by
  let K₀:=filledJuliaSet d y
  let U:=K₀ᶜ
  let V:={w:ℂ|1<‖w‖}
  let φ:=globalPhi d hd y
  let χ:=globalChi d hd y
  let A:ℂ→ℂ:=fun w=>φ (C (χ w))
  let t₀:=Real.exp η
  have ht₀:1<t₀:=Real.one_lt_exp_iff.mpr hη
  have hDom(z:ℂ)(hz:z∈U):(y,z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y z
    rw[greenPotential_zero_of_mem hd hy];exact greenPotential_pos_of_not_mem_filled hd hz
  have hRound(w:ℂ)(hw:w∈V):(y,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd hy,Real.exp_zero]
  have hφ:DifferentiableOn ℂ φ U:=by
    change DifferentiableOn ℂ (globalPhi d hd y) (filledJuliaSet d y)ᶜ
    rw[←actual_domain_eq_basin d hd hy];exact differentiableOn_globalPhi d hd y
  have hχ:DifferentiableOn ℂ χ V:=globalChi_holomorphic d hd hy
  have hφNorm(z:ℂ)(hz:z∈U):‖φ z‖=Real.exp (greenPotential d y z):=
    (globalChart d hd).phi_norm (y,z) (hDom z hz)
  have hφm:MapsTo φ U V:=fun z hz=>by
    change 1<‖φ z‖
    rw[hφNorm z hz,←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hχm:MapsTo χ V U:=by
    intro w hw
    have hh:χ w∈{z:ℂ|greenPotential d y 0<greenPotential d y z}:=
      (globalChart d hd).chi_maps (y,w) (hRound w hw)
    rwa[actual_domain_eq_basin d hd hy] at hh
  have hL:∀z∈U,χ (φ z)=z:=fun z hz=>(globalChart d hd).chi_phi (y,z) (hDom z hz)
  have hR:∀w∈V,φ (χ w)=w:=fun w hw=>(globalChart d hd).phi_chi (y,w) (hRound w hw)
  have hCU:C '' U=U:=by change C ''K₀ᶜ=K₀ᶜ;rw[C.image_compl,hCore]
  have hCm:MapsTo C U U:=fun z hz=>hCU ▸ mem_image_of_mem C hz
  have hAm:MapsTo A V V:=fun w hw=>hφm (hCm (hχm hw))
  have hA:ContinuousOn A V:=
    hφ.continuousOn.comp (C.continuous.continuousOn.comp hχ.continuousOn hχm)
      (fun w hw=>hCm (hχm hw))
  have hAN:∀w,1<‖w‖→A w≠0:=fun w hw=>norm_pos_iff.1 (zero_lt_one.trans (hAm hw))
  have hFout(z:ℂ)(hz:z∈U):criticalIter d y z∈U:=fun he=>
    hz (by change z∈filledJuliaSet d y;rw[←preimage_filledJuliaSet hd y];exact he)
  have hConj(z:ℂ)(hz:z∈U):φ (criticalIter d y z)=(φ z)^d:=(globalChart d hd).conjugacy (y,z) (hDom z hz)
  have hAPow:∀w,1<‖w‖→‖w‖<t₀→A (w^d)=(A w)^d:=by
    intro w hw hwt
    have hχOut:=hχm hw
    have hχStep:χ (w^d)=criticalIter d y (χ w):=by
      have he:=hL _ (hFout _ hχOut)
      rw[hConj _ hχOut,hR _ hw] at he
      exact he
    have hGreen:greenPotential d y (χ w)<η:=by
      apply Real.exp_lt_exp.mp
      rw[←hφNorm _ hχOut,hR _ hw]
      exact hwt
    change φ (C (χ (w^d)))=(φ (C (χ w)))^d
    rw[hχStep,←hComm _ hGreen,hConj _ (hCm hχOut)]
  have hCy:C y=y:=by
    have he:=hComm 0 (by rw[greenPotential_zero_of_mem hd hy];exact hη)
    rw[hC0] at he
    simpa[criticalIter,zero_pow (by omega:d≠0)] using he.symm
  obtain ⟨Q,βQ,hQ,hQ0,hQExt⟩:=actual_centralizer_round_extension hd hy hC hC0 hCore (a:=2) (by norm_num)
  obtain ⟨Lq,hLq,hLE⟩:=actual_exterior_log_from_high_extension hA hAN
    (SensePreserving.of_orientationPreservingHomeo hQ.1) hQ0 (by norm_num:1<(2:ℝ)) (fun w hw=>(hQExt w hw).symm)
  obtain ⟨ζ,hζ,hζn,M,hM,hME,hMPow⟩:=actual_exterior_log_deck_normalize hd hLq hLE ht₀ hAPow
  let δ:ℝ:=(1+t₀)/2
  have hδ:1<δ:=by dsimp[δ];linarith
  have hδt:δ<t₀:=by dsimp[δ];linarith
  obtain ⟨B,hB,hBound⟩:=actual_zero_twist_log_first_exit_bound hd hM ht₀ hMPow hδ hδt
  let s:ℝ:=min (Real.log δ/(2*(d:ℝ))) (Real.pi/(4*(d:ℝ)^2*(B+1)))
  have hs:0<s:=lt_min (div_pos (Real.log_pos hδ) (by positivity)) (div_pos Real.pi_pos (by positivity))
  have hdR:0<(d:ℝ):=by positivity
  have hsD:(d:ℝ)*s<Real.log δ:=by
    have he:=mul_le_mul_of_nonneg_left (min_le_left (Real.log δ/(2*(d:ℝ))) (Real.pi/(4*(d:ℝ)^2*(B+1)))) hdR.le
    dsimp[s] at *
    have hHalf:(d:ℝ)*(Real.log δ/(2*(d:ℝ)))=Real.log δ/2:=by field_simp
    rw[hHalf] at he
    linarith[Real.log_pos hδ]
  have hsB:B*((d:ℝ)*s)<Real.pi/(2*(d:ℝ)):=by
    have he:=mul_le_mul_of_nonneg_left
      (min_le_right (Real.log δ/(2*(d:ℝ))) (Real.pi/(4*(d:ℝ)^2*(B+1)))) (show 0≤B*(d:ℝ) by positivity)
    change B*(d:ℝ)*s≤_ at he
    have heB:B/(B+1)<1:=by apply (div_lt_iff₀ (by positivity)).2;linarith
    have hE:B*(d:ℝ)*(Real.pi/(4*(d:ℝ)^2*(B+1)))=
        (B/(B+1))*(Real.pi/(4*(d:ℝ))) :=by field_simp <;> ring
    rw[hE] at he
    have hSmall:=mul_lt_mul_of_pos_right heB (show 0<Real.pi/(4*(d:ℝ)) by positivity)
    rw [one_mul] at hSmall
    rw [←mul_assoc]
    exact (he.trans_lt hSmall).trans (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith only [hdR]))
  let a:=Real.exp (s/4)
  let ell:=Real.exp (s/2)
  let t:=Real.exp (3*s/4)
  let u:=Real.exp s
  let b:=Real.exp ((d:ℝ)*s)
  have ha:1<a:=Real.one_lt_exp_iff.mpr (by positivity)
  have haell:a<ell:=Real.exp_lt_exp.mpr (by linarith[hs])
  have hellt:ell<t:=Real.exp_lt_exp.mpr (by linarith[hs])
  have htu:t<u:=Real.exp_lt_exp.mpr (by linarith[hs])
  have hd2:2≤(d:ℝ):=by exact_mod_cast hd
  have hub:u<b:=Real.exp_lt_exp.mpr (by nlinarith[hs,hd2])
  have htδ:t<δ:=(htu.trans hub).trans (by rw[←Real.exp_log (zero_lt_one.trans hδ)];exact Real.exp_lt_exp.mpr hsD)
  have hbδ:b<δ:=by rw[←Real.exp_log (zero_lt_one.trans hδ)];exact Real.exp_lt_exp.mpr hsD
  have hPowLow:t<ell^d:=by
    dsimp[t,ell]
    rw[←Real.exp_nat_mul]
    exact Real.exp_lt_exp.mpr (by nlinarith[hs,hd2])
  have hPowHigh:u^d≤b:=by dsimp[u,b];rw[←Real.exp_nat_mul]
  obtain ⟨Q',βQ',hQ',hQ'0,hQ'Ext⟩:=actual_centralizer_round_extension hd hy hC hC0 hCore ha
  have hζ0:ζ≠0:=by intro he;rw[he,norm_zero] at hζn;norm_num at hζn
  obtain ⟨βζ,hζQC,_⟩:=GeneralMultibrot.ActualUniformGRPrincipal.actual_affine_K_one (a:=ζ) hζ0 0
  let A':ℂ≃ₜℂ:=Q'.trans (Homeomorph.mulLeft₀ ζ hζ0)
  have hζQC':IsQCAnalytic (Homeomorph.mulLeft₀ ζ hζ0) βζ:=by simpa using hζQC
  obtain ⟨βA,hA'⟩:=qc_comp hζQC' hQ'
  have hA'0:A' 0=0:=by change ζ*Q' 0=0;rw[hQ'0,mul_zero]
  have hA'Ext(w:ℂ)(hw:a≤‖w‖):A' w=ζ*A w:=by
    change ζ*Q' w=_
    rw[hQ'Ext _ hw]
  let K:={w:ℂ|a≤‖w‖∧‖w‖≤b}
  have hK:IsCompact K:=by
    have he:K=closedBall (0:ℂ) b∩{w:ℂ|a≤‖w‖}:=by ext w;simp[K,and_comm]
    rw[he];exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKne:K.Nonempty:=by
    refine ⟨(a:ℂ),?_⟩
    change a≤‖(a:ℂ)‖∧‖(a:ℂ)‖≤b
    rw[Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans ha).le]
    exact ⟨le_rfl,(haell.trans (hellt.trans (htu.trans hub))).le⟩
  obtain ⟨wmin,hwmin,hMin⟩:=hK.exists_isMinOn hKne A'.continuous.norm.continuousOn
  have hMinOne:1<‖A' wmin‖:=by
    rw[hA'Ext _ hwmin.1,norm_mul,hζn,one_mul]
    exact hAm (ha.trans_le hwmin.1)
  let r:ℝ:=(1+min a ‖A' wmin‖)/2
  have hr:1<r:=by dsimp[r];linarith[lt_min ha hMinOne]
  have hra:r<a:=by dsimp[r];linarith[min_le_left a ‖A' wmin‖]
  obtain ⟨P,hP⟩:=(hK.image A'.continuous).isBounded.exists_norm_le
  let R:ℝ:=max b P+1
  have hbR:b<R:=by dsimp[R];linarith[le_max_left b P]
  have hHK:∀w:ℂ,a≤‖w‖→‖w‖≤b → r<‖A' w‖∧‖A' w‖<R:=by
    intro w hw₁ hw₂
    have hh : ‖A' wmin‖ ≤ ‖A' w‖ :=hMin ⟨hw₁,hw₂⟩
    have hp:=hP _ (mem_image_of_mem A' (show w∈K from ⟨hw₁,hw₂⟩))
    dsimp[r,R]
    exact ⟨by linarith[min_le_right a ‖A' wmin‖],by linarith[le_max_right b P]⟩
  have hMcont:ContinuousOn M K:=hM.mono fun _ hz=>ha.trans_le hz.1
  have hMlog:∀w:ℂ,a≤‖w‖→‖w‖≤b→exp (M w)=A' w/w:=by
    intro w hw _
    rw[hA'Ext _ hw]
    exact hME _ (ha.trans_le hw)
  have hMsmall:∀w:ℂ,a≤‖w‖→‖w‖≤b→‖M w‖<Real.pi/(2*(d:ℝ)):=by
    intro w hw₁ hw₂
    have hbound:=hBound w (ha.trans_le hw₁) (hw₂.trans_lt hbδ)
    have hlog:Real.log ‖w‖≤(d:ℝ)*s:=by rw[←Real.log_exp ((d:ℝ)*s)];exact Real.log_le_log (zero_lt_one.trans (ha.trans_le hw₁)) hw₂
    exact (hbound.trans (mul_le_mul_of_nonneg_left hlog hB.le)).trans_lt hsB
  have hζpow:ζ^d=ζ:=by rw[←show d-1+1=d by omega,pow_succ,hζ,one_mul]
  have hAP:∀w,1<‖w‖→‖w‖≤t→ζ*A (w^d)=(ζ*A w)^d:=by
    intro w hw hwt
    rw[hAPow w hw (hwt.trans_lt (htδ.trans hδt)),mul_pow,hζpow]
  have hConj:∀w,ell<‖w‖→‖w‖<u→A' (w^d)=(A' w)^d:=by
    intro w hw₁ hw₂
    have hwA:a≤‖w‖:=(haell.trans hw₁).le
    have hwdA:a≤‖w^d‖:=by rw[norm_pow];exact (haell.trans (hellt.trans hPowLow)).le.trans (pow_le_pow_left₀ (zero_le_one.trans (ha.trans haell).le) hw₁.le d)
    rw[hA'Ext _ hwdA,hA'Ext _ hwA,hAPow _ (ha.trans_le hwA) (hw₂.trans (hub.trans (hbδ.trans hδt))),mul_pow,hζpow]
  obtain ⟨G,β,KQ,hKQ,hG,hGK,hG0,hOut,hPow,ρ,hρ,hInner⟩:=
    actual_outer_preserving_zero_twist_tower hd hA' hA'0 hr hra (haell.trans hellt)
      (htu.trans hub) hbR haell hellt htu hub hPowLow hPowHigh hHK hMcont hMlog hMsmall hConj
  have hOut':∀n w,ell<‖w‖→G n w=ζ*A w:=by
    intro n w hw
    rw[hOut _ _ hw,hA'Ext _ (haell.trans hw).le]
  have hζ1:=actual_nonzero_model_centralizer_deck_eliminated hd hy hy0 hC hC0 hCy hCore hHybrid
    hζn hKQ hG hGK hρ hInner (ha.trans haell) hellt hOut' hPow hAP
  refine ⟨ell,t,ρ,G,β,KQ,hKQ,ha.trans haell,hellt,hρ,hG,hGK,hInner,?_,hPow,?_⟩
  · simpa[hζ1,one_mul,A] using hOut'
  · simpa[hζ1,one_mul,A] using hAP
end GeneralMultibrot.ActualPrimitiveCentralizerZeroTwistTower
