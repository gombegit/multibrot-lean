/- Reconstructed actual local analytic QC chart of every finite
pseudo-iterate off its critical orbit. No return-invariant coefficient. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import GeneralMultibrot.RigidityLocalQC
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
set_option maxHeartbeats 2500000

theorem actual_pseudo_finite_local_qc_germ {d:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}
    {β:NoWanderingDomains.BeltramiCoeff}(hφQC:NoWanderingDomains.IsQCAnalytic φ β)
    (hφ0:φ 0=0)(n:ℕ){z:ℂ}(hReg:∀i<n,(criticalIter d c∘φ)^[i] z≠0):
    ∃H:ℂ→ℂ,∃γ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H γ∧
      H=ᶠ[𝓝 z]((criticalIter d c∘φ)^[n]):=by
  let F:=criticalIter d c∘φ
  have hF:Continuous F:=(by unfold criticalIter;fun_prop:Continuous (criticalIter d c)).comp φ.continuous
  induction n with
  |zero=>
    obtain ⟨β,hβ⟩:=qc_affine (show (1:ℂ)≠0 by norm_num) 0
    refine ⟨fun w=>1*w+0,β,hβ,?_⟩
    filter_upwards with w
    simp
  |succ n ih=>
    obtain ⟨A,α,hA,hEq⟩:=ih (fun i hi=>hReg i (by omega))
    have hφnz:φ (F^[n] z)≠0:=fun he=>hReg n (by omega) (φ.injective (he.trans hφ0.symm))
    have hDer:deriv (criticalIter d c) (φ (F^[n] z))≠0:=by
      rw[show deriv (criticalIter d c) (φ (F^[n] z))=(d:ℂ)*(φ (F^[n] z))^(d-1) by
        unfold criticalIter;simpa using ((hasDerivAt_pow d (φ (F^[n] z))).add_const c).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hφnz)
    obtain ⟨B,δ,hB,hBE⟩:=qc_extend_holomorphic_germ
      (f:=criticalIter d c) (p:=φ (F^[n] z)) (by unfold criticalIter;fun_prop) hDer
    obtain ⟨ξ,hξ⟩:=qc_comp hφQC hA
    obtain ⟨η,hη⟩:=qc_comp hB hξ
    refine ⟨B∘φ∘A,η,?_ ,?_⟩
    · exact hη
    · have hBE':∀ᶠ w in 𝓝 z,B (φ (F^[n] w))=criticalIter d c (φ (F^[n] w)):=
        hBE.comp_tendsto (φ.continuous.comp (hF.iterate n)).continuousAt
      filter_upwards[hEq,hBE'] with w hw hw'
      change B (φ (A w))=F^[n+1] w
      rw[hw,hw',iterate_succ_apply']
      rfl
end GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
