/- Exact global QC continuation of the literal own ordinary
exterior chart below any PRESCRIBED positive radius r₀>1.
The original marked critical orbit point maps to zero. The
analytic disk used to extend the reciprocal germ is strictly
inside its known domain; no extension through the compact
core's boundary is needed. -/
module
public import GeneralMultibrot.ActualB13ExteriorQCFragment
public import GeneralMultibrot.ActualB13CalibratedOrdinaryRoundChart
public import GeneralMultibrot.ActualAKLSPolynomialQCLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualAnalyticDiskQCExtension GeneralMultibrot.ActualAKLSInversionLocalQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_calibrated_ordinary_QC_chart {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){x:ℂ}(hx:x∈K)
    {r₀ R:ℝ}(hr₀:1<r₀)(hR:r₀≤R):
    ∃χ:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic χ β∧χ x=0∧
      (∀z∉K,r₀≤‖θ z‖→χ z=θ z/(R:ℂ))∧
      (∀z:ℂ,radius K θ z≤r₀→‖χ z‖≤r₀/R)∧
      ∀ρ:ℝ,r₀/R≤ρ→{z:ℂ|‖χ z‖≤ρ}=closedOrdinaryDisk K θ (R*ρ):=by
  let B:ℂ→ℂ:=fun z=>φ z-x
  have hr:0<r₀:=one_pos.trans hr₀
  have hR0:0<R:=hr.trans_le hR
  obtain ⟨k,hk,hRatio⟩:=E.phi_norm
  have hX:Tendsto (fun z:ℂ=>x/z) (cobounded ℂ) (𝓝 0):=by
    simpa only[div_eq_mul_inv,mul_zero] using (tendsto_inv₀_cobounded (α:=ℂ)).const_mul x
  have hBr:Tendsto (fun z:ℂ=>B z/z) (cobounded ℂ) (𝓝 k):=by
    simpa only[B,sub_div,sub_zero] using hRatio.sub hX
  have hBd:DifferentiableOn ℂ B {z:ℂ|1<‖z‖}:=E.phi_diff.sub_const x
  have hBi:InjOn B {z:ℂ|1<‖z‖}:=by
    intro z hz w hw h
    have he:φ z=φ w:=by
      change φ z-x=φ w-x at h
      linear_combination h
    exact (E.left z hz).symm.trans ((congrArg θ he).trans (E.left w hw))
  have hBn:∀z:ℂ,1<‖z‖→B z≠0:=by
    intro z hz he
    exact (E.phi_maps hz) ((sub_eq_zero.1 he).symm ▸ hx)
  obtain ⟨hDer,hGd,hGi⟩:=actual_reciprocal_analytic_germ (R:=1) (by norm_num) hBd hBi hBn hk hBr
  let c:ℝ:=r₀⁻¹
  let lam:ℝ:=(1+r₀)/2
  have hc:0<c:=inv_pos.2 hr
  have hc0:(c:ℂ)≠0:=by exact_mod_cast hc.ne'
  have hLam:1<lam:=by dsimp[lam];linarith
  have hLamR:lam<r₀:=by dsimp[lam];linarith
  let f:ℂ→ℂ:=fun z=>reciprocalGerm B ((c:ℂ)*z)
  have hMapC:MapsTo (fun z:ℂ=>(c:ℂ)*z) (closedBall 0 lam) (ball 0 ((1:ℝ)⁻¹)):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hc.le,inv_one]
    have hzN:=mem_closedBall_zero_iff.1 hz
    exact (mul_le_mul_of_nonneg_left hzN hc.le).trans_lt (by
      dsimp[c];rw[←div_eq_inv_mul];exact (div_lt_one hr).2 hLamR)
  have hMapO:MapsTo (fun z:ℂ=>(c:ℂ)*z) (ball 0 lam) (ball 0 ((1:ℝ)⁻¹)):=
    hMapC.mono_left ball_subset_closedBall
  have hfd:DifferentiableOn ℂ f (ball 0 lam):=
    hGd.comp ((differentiableOn_const (c:ℂ)).mul differentiableOn_id) hMapO
  have hfi:InjOn f (ball 0 lam):=by
    intro z hz w hw he
    exact mul_left_cancel₀ hc0 (hGi (hMapO hz) (hMapO hw) he)
  have hfc:ContinuousOn f (closedBall 0 lam):=
    hGd.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hMapC
  obtain ⟨w,hw,hMax⟩:=(isCompact_closedBall (0:ℂ) lam).exists_isMaxOn
    ⟨0,mem_closedBall_self (zero_lt_one.trans hLam).le⟩ hfc.norm
  let ρ:=‖f w‖+c+1
  have hcρ:c<ρ:=by dsimp[ρ];linarith[norm_nonneg (f w)]
  have hMap:MapsTo f (ball 0 lam) (ball 0 ρ):=by
    intro z hz
    rw[mem_ball_zero_iff]
    exact (hMax (ball_subset_closedBall hz)).trans_lt (by dsimp[ρ];linarith)
  obtain ⟨Ω,bΩ,hΩ,hΩin,hΩout⟩:=actual_qc_analytic_disk_extension hLam hc hcρ hfd hfi hMap
  have hΩin':∀z:ℂ,‖z‖≤c→Ω z=reciprocalGerm B z:=by
    intro z hz
    rw[hΩin _ hz]
    change reciprocalGerm B ((c:ℂ)*(z/(c:ℂ)))=reciprocalGerm B z
    rw[mul_comm (c:ℂ),div_mul_cancel₀ _ hc0]
  have hΩ0:Ω 0=0:=by rw[hΩin' 0 (by simp[hc.le])];simp[reciprocalGerm]
  obtain ⟨bF,hF,hF0,_⟩:=actual_inversion_conj_compact_QC hΩ hΩ0 (hc.trans hcρ) hΩout
  let F:=hF.1.1.homeomorph (invConj Ω)
  have hFLarge:∀z:ℂ,r₀≤‖z‖→F z=B z:=by
    intro z hz
    have hz0:z≠0:=norm_pos_iff.1 (hr.trans_le hz)
    have hInv:‖z⁻¹‖≤c:=by
      rw[norm_inv]
      exact (inv_le_inv₀ (norm_pos_iff.2 hz0) hr).2 hz
    change invConj Ω z=B z
    simp[invConj,hΩin' _ hInv,reciprocalGerm,inv_ne_zero hz0]
  have hF0':F 0=0:=hF0
  obtain ⟨bInv,hInv⟩:=hF.inverse_isQCAnalytic
  obtain ⟨bA,hA,_⟩:=actual_affine_QC_one (a:=1) one_ne_zero (-x)
  obtain ⟨bC,hC,_⟩:=actual_affine_QC_one (a:=(R:ℂ)⁻¹) (by exact inv_ne_zero (Complex.ofReal_ne_zero.2 hR0.ne')) 0
  obtain ⟨bIA,hIA⟩:=qc_comp hInv hA
  obtain ⟨β,hQC⟩:=qc_comp hC hIA
  let χ:ℂ≃ₜℂ:=(Homeomorph.addRight (-x)).trans (F.symm.trans
    (Homeomorph.mulLeft₀ ((R:ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.2 hR0.ne'))))
  have hQ:NoWanderingDomains.IsQCAnalytic χ β:=by
    have hEq : (χ:ℂ→ℂ) = ((fun z:ℂ=>(R:ℂ)⁻¹*z+0) ∘ (F.symm:ℂ→ℂ) ∘ fun z:ℂ=>1*z+-x) := by
      funext z
      change (R:ℂ)⁻¹*F.symm (z+-x)=(R:ℂ)⁻¹*F.symm (1*z+-x)+0
      simp only[one_mul,add_zero]
    rw[hEq]
    exact hQC
  have hχ0:χ x=0:=by
    change (R:ℂ)⁻¹*F.symm (x+-x)=0
    have hInv0 : F.symm 0=0 := by
      have H := congrArg F.symm hF0'
      rw[F.symm_apply_apply] at H
      exact H.symm
    rw[add_neg_cancel,hInv0,mul_zero]
  have hχ(z:ℂ)(hz:z∉K)(hz':r₀≤‖θ z‖):χ z=θ z/(R:ℂ):=by
    have he:F (θ z)=z-x:=by
      rw[hFLarge _ hz']
      change φ (θ z)-x=z-x
      rw[E.right _ hz]
    change (R:ℂ)⁻¹*F.symm (z+-x)=θ z/(R:ℂ)
    rw[←sub_eq_add_neg,←he,F.symm_apply_apply,div_eq_mul_inv,mul_comm]
  have hSmall(z:ℂ)(hz:radius K θ z≤r₀):‖χ z‖≤r₀/R:=by
    let w:=F.symm (z-x)
    have hw:F w=z-x:=F.apply_symm_apply _
    have hwN:‖w‖≤r₀:=by
      by_contra! h
      have hE:w∈exterior:=by
        change 1<‖w‖
        exact hr₀.trans h
      have hEq:F w=B w:=hFLarge _ h.le
      have hZ:φ w=z:=by
        have H : φ w-x=z-x := hEq.symm.trans hw
        linear_combination H
      have hzK:z∉K:=hZ ▸ E.phi_maps hE
      rw[radius,if_neg hzK,←hZ,E.left _ hE] at hz
      exact h.not_ge hz
    change ‖(R:ℂ)⁻¹*F.symm (z+-x)‖≤r₀/R
    rw[←sub_eq_add_neg,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hR0.le]
    simpa [w,div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hwN (inv_nonneg.2 hR0.le)
  refine ⟨χ,β,hQ,hχ0,hχ,hSmall,?_⟩
  intro ρ hρ
  ext z
  by_cases hz:radius K θ z≤r₀
  · constructor
    · intro _
      change radius K θ z≤R*ρ
      exact hz.trans (by simpa only[mul_comm ρ R] using (div_le_iff₀ hR0).1 hρ)
    · exact fun _=>(hSmall z hz).trans hρ
  · have hz':r₀<radius K θ z:=lt_of_not_ge hz
    have hzK:z∉K:=fun hh=>by rw[radius,if_pos hh] at hz';linarith
    rw[radius,if_neg hzK] at hz'
    change ‖χ z‖≤ρ↔radius K θ z≤R*ρ
    rw[hχ z hzK hz'.le,norm_div,norm_real,Real.norm_of_nonneg hR0.le,radius,if_neg hzK,
      div_le_iff₀ hR0,mul_comm ρ R]

end GeneralMultibrot.ActualNormalizedFilledEnd
