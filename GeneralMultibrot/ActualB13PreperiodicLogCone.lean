/- An actual continuous finite root of a genuine periodic
exterior logarithmic cone preserves the full cone at its selected
preperiodic mark. No independent root or symbolic ray branch
is chosen; the connected local root limit fixes it. -/
module
public import GeneralMultibrot.ActualInvariantPreperiodicAccess
public import GeneralMultibrot.ActualB13InvariantLogCone
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualInvariantPreperiodicAccess
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_preperiodic_root_log_cone {M:ℕ}(hM:0<M){r C:ℝ}(hr:0<r)(hC:0≤C)
    {F W:ℝ→ℂ}{v:ℂ}(hv:‖v‖=1)
    (hF:ContinuousOn F (Ioo 0 r))(hW:ContinuousOn W (Ioo 0 r))
    (hLim:Tendsto W (𝓝[>]0) (𝓝 0))
    (hEq:∀t∈Ioo 0 r,F t^M=exp (W t)*v)
    (hCone:∀t∈Ioo 0 r,0<(W t).re∧‖W t‖≤C*(W t).re):
    ∃p:ℂ,∃s>0,s<r∧‖p‖=1∧p^M=v∧Tendsto F (𝓝[>]0) (𝓝 p)∧
      Tendsto (fun t=>W t/(M:ℂ)) (𝓝[>]0) (𝓝 0)∧
      ContinuousOn (fun t=>W t/(M:ℂ)) (Ioo 0 s)∧
      ∀t∈Ioo 0 s,F t=exp (W t/(M:ℂ))*p∧0<(W t/(M:ℂ)).re∧
        ‖W t/(M:ℂ)‖≤C*(W t/(M:ℂ)).re:=by
  have hME:0<(M:ℝ):=by exact_mod_cast hM
  have hMC:(M:ℂ)≠0:=Nat.cast_ne_zero.2 hM.ne'
  have hv0:v≠0:=norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 r:=Ioo_mem_nhdsGT hr
  have hFpow:Tendsto (fun t=>F t^M) (𝓝[>]0) (𝓝 v):=by
    have h:=(Complex.continuous_exp.continuousAt.tendsto.comp hLim).mul_const v
    rw[Complex.exp_zero,one_mul] at h
    exact h.congr' (hEv.mono fun t ht=>(hEq t ht).symm)
  obtain ⟨p,hp,hPow,hPL,hRoot⟩:=local_power_root_limit_and_representation hM hr hF hv hFpow
  have hIm:Tendsto (fun t=>(W t).im) (𝓝[>]0) (𝓝 0):=by
    simpa only[Function.comp_def,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp hLim
  have hNear:∀ᶠ t in 𝓝[>] (0:ℝ),F t=p*exp (W t/(M:ℂ)):=by
    filter_upwards[hRoot,hEv,hIm.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)]
      with t ht ht' hSmall
    rw[hEq t ht',mul_div_cancel_right₀ _ hv0,Complex.log_exp hSmall.1 hSmall.2.le] at ht
    exact ht
  obtain ⟨δ,hδ,hNear'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hNear
  let s:=min δ r/2
  have hs:0<s:=half_pos (lt_min hδ hr)
  have hsr:s<r:=(half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
  have hsδ:s<δ:=(half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)
  have hSub:Ioo (0:ℝ) s⊆Ioo 0 r:=fun t ht=>⟨ht.1,ht.2.trans hsr⟩
  refine ⟨p,s,hs,hsr,hp,hPow,hPL,?_,(hW.mono hSub).div_const _,?_⟩
  · simpa using hLim.div_const (M:ℂ)
  · intro t ht
    have hE:F t=p*exp (W t/(M:ℂ)):=hNear' ⟨ht.1,ht.2.trans hsδ⟩
    have hRe:(W t/(M:ℂ)).re=(W t).re/(M:ℝ):=by
      rw[div_eq_mul_inv,←ofReal_natCast,←ofReal_inv,mul_comm,re_ofReal_mul,div_eq_mul_inv,mul_comm]
    refine ⟨hE.trans (mul_comm _ _),by rw[hRe];exact div_pos (hCone t (hSub ht)).1 hME,?_⟩
    rw[norm_div,Complex.norm_natCast,hRe]
    exact (div_le_iff₀ hME).2 (by
      calc ‖W t‖≤C*(W t).re:=(hCone t (hSub ht)).2
           _=C*((W t).re/(M:ℝ))*(M:ℝ):=by field_simp)

end GeneralMultibrot.ActualNormalizedFilledEnd
