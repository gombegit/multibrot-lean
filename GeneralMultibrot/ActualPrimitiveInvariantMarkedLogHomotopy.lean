/- A true invariant approach and its fixed radial ray have the same
external access, not merely the same landing. The logarithmic
interpolation is entirely outside the model filled Julia set and
lands uniformly in the interpolation parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveFullInvariantAccess
public import GeneralMultibrot.ActualInvariantExteriorAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.InvariantAccessCone GeneralMultibrot.ActualPrimitiveFullInvariantAccess
namespace GeneralMultibrot.ActualPrimitiveInvariantMarkedLogHomotopy
set_option maxHeartbeats 4500000

theorem actual_invariant_access_marked_log_homotopy {d:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈multibrotSet d){r L:ℝ}(hr:0<r)(hL:1<L)
    {γ:ℝ→ℂ}(hγ:ContinuousOn γ (Ioo 0 r))
    (hOut:∀t∈Ioo 0 r,γ t∉filledJuliaSet d c)
    (hMap:∀t∈Ioo 0 (r/L),criticalIter d c (γ t)=γ (L*t))
    (hLim:Tendsto γ (𝓝[>]0) (𝓝 b)):
    ∃(u:ℂ)(W:ℝ→ℂ)(s:ℝ)(ρ:ℝ→ℝ)(H:ℝ→ℝ→ℂ),
      ‖u‖=1∧u^d=u∧0<s∧s<r∧
      ContinuousOn W (Ioo 0 r)∧
      (∀t∈Ioo 0 r,globalPhi d hd c (γ t)=Complex.exp (W t)*u)∧
      Tendsto W (𝓝[>]0) (𝓝 0)∧
      Tendsto ρ (𝓝[>]0) (𝓝[>]0)∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)∧
      ContinuousOn (fun p:ℝ×ℝ=>H p.1 p.2) (Ioo 0 s×ˢ Icc 0 1)∧
      (∀t∈Ioo 0 s,0<ρ t∧H t 0=γ t∧
        H t 1=rayPt (fun p=>globalChi d hd p.1 p.2) c u (ρ t))∧
      (∀t∈Ioo 0 s,∀v∈Icc (0:ℝ) 1,H t v∉filledJuliaSet d c)∧
      TendstoUniformlyOn H (fun _=>b) (𝓝[>]0) (Icc 0 1):=by
  let F:=fun t=>globalPhi d hd c (γ t)
  let Ch:=globalChart d hd
  have hDom(t:ℝ)(ht:t∈Ioo 0 r):(c,γ t)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c (γ t)
    rw[greenPotential_zero_of_mem hd hc]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hF:ContinuousOn F (Ioo 0 r):=Ch.phi_cont.comp (continuousOn_const.prodMk hγ) hDom
  have hNorm(t:ℝ)(ht:t∈Ioo 0 r):1<‖F t‖:=by
    have he:=Ch.phi_norm _ (hDom t ht)
    change ‖F t‖=Real.exp (greenPotential d c (γ t)) at he
    rw[he,Real.one_lt_exp_iff]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hEq(t:ℝ)(ht:t∈Ioo 0 (r/L)):F (L*t)=F t^d:=by
    have ht':t∈Ioo 0 r:=⟨ht.1,ht.2.trans (div_lt_self hr hL)⟩
    have he:=Ch.conjugacy _ (hDom t ht')
    change globalPhi d hd c (criticalIter d c (γ t))=F t^d at he
    rwa[hMap t ht] at he
  obtain ⟨u,W,s,C,hu,huP,hs,hsr,hC,hWc,hW,hWlim,hCone⟩:=
    invariant_exterior_full_log_cone hd hL hr hF hNorm hEq
  let ρ:ℝ→ℝ:=fun t=>(W t).re
  let Q:ℝ→ℂ:=fun t=>W t/(ρ t:ℂ)
  let V:ℝ→ℝ→ℂ:=fun t v=>(1-(v:ℂ))*Q t+(v:ℂ)
  let H:ℝ→ℝ→ℂ:=fun t v=>globalChi d hd c (Complex.exp ((ρ t:ℂ)*V t v)*u)
  have hSub:Ioo (0:ℝ) s⊆Ioo 0 r:=fun t ht=>⟨ht.1,ht.2.trans hsr⟩
  have hρ(t:ℝ)(ht:t∈Ioo 0 s):0<ρ t:=(hW t (hSub ht)).1
  have hρlim:Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · change Tendsto (Complex.re∘W) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℂ).re))
      exact (Complex.continuous_re.tendsto (0:ℂ)).comp hWlim
    · have hMem:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 s:=Ioo_mem_nhdsGT hs
      exact hMem.mono (fun t ht=>hρ t ht)
  have hρ0(t:ℝ)(ht:t∈Ioo 0 s):(ρ t:ℂ)≠0:=by exact_mod_cast (hρ t ht).ne'
  have hQre(t:ℝ)(ht:t∈Ioo 0 s):(Q t).re=1:=by
    dsimp[Q]
    rw[div_ofReal_re]
    exact div_self (hρ t ht).ne'
  have hQnorm(t:ℝ)(ht:t∈Ioo 0 s):‖Q t‖≤C:=by
    dsimp[Q]
    rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (hρ t ht).le]
    exact (div_le_iff₀ (hρ t ht)).2 (hCone t ht)
  let K:Set ℂ:=closedBall 0 (C+1)∩{z|z.re=1}
  have hK:IsCompact K:=(isCompact_closedBall (0:ℂ) (C+1) : IsCompact (closedBall (0:ℂ) (C+1))).inter_right (isClosed_eq continuous_re continuous_const)
  have hKR:K⊆{z:ℂ|0<z.re}:=fun z hz=>by change 0<z.re;rw[hz.2];norm_num
  have hVK(t v:ℝ)(ht:t∈Ioo 0 s)(hv:v∈Icc 0 1):V t v∈K:=by
    have hre:(V t v).re=1:=by
      dsimp[V]
      simp only[add_re,mul_re,sub_re,one_re,ofReal_re,sub_im,one_im,ofReal_im,sub_zero,zero_mul,mul_zero,hQre t ht]
      ring
    refine ⟨mem_closedBall_zero_iff.2 ?_,hre⟩
    dsimp[V]
    have hN:=norm_add_le ((1-(v:ℂ))*Q t) (v:ℂ)
    rw[norm_mul,show 1-(v:ℂ)=((1-v:ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hv.2),Complex.norm_real,Real.norm_of_nonneg hv.1] at hN
    have hQ:=mul_le_mul_of_nonneg_left (hQnorm t ht) (sub_nonneg.mpr hv.2)
    have hB:(1-v)*C+v≤C+1:=by nlinarith [mul_nonneg hv.1 hC.le,hv.2]
    rw[show 1-(v:ℂ)=((1-v:ℝ):ℂ) by push_cast;ring]
    exact hN.trans ((add_le_add_left hQ v).trans hB)
  have hTarget(t v:ℝ)(ht:t∈Ioo 0 s)(hv:v∈Icc 0 1):
      (c,Complex.exp ((ρ t:ℂ)*V t v)*u)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖Complex.exp ((ρ t:ℂ)*V t v)*u‖
    rw[greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_mul,hu,mul_one,norm_exp,
      Real.one_lt_exp_iff,re_ofReal_mul,(hVK t v ht hv).2,mul_one]
    exact hρ t ht
  have hOutside(t v:ℝ)(ht:t∈Ioo 0 s)(hv:v∈Icc 0 1):H t v∉filledJuliaSet d c:=by
    have h:=Ch.chi_maps _ (hTarget t v ht hv)
    change greenPotential d c 0<greenPotential d c (H t v) at h
    intro hK'
    rw[greenPotential_zero_of_mem hd hc,greenPotential_zero_of_mem_filled hd hK'] at h
    exact (lt_irrefl _ h)
  have hH0(t:ℝ)(ht:t∈Ioo 0 s):H t 0=γ t:=by
    have he:(ρ t:ℂ)*V t 0=W t:=by
      dsimp[V,Q]
      simp only[sub_zero,one_mul,add_zero]
      field_simp [hρ0 t ht]
    dsimp[H]
    rw[he,←(hW t (hSub ht)).2]
    exact Ch.chi_phi _ (hDom t (hSub ht))
  have hH1(t:ℝ)(ht:t∈Ioo 0 s):H t 1=rayPt (fun p=>globalChi d hd p.1 p.2) c u (ρ t):=by
    have he:V t 1=1:=by simp[V]
    rw[show H t 1=globalChi d hd c (Complex.exp ((ρ t:ℂ)*V t 1)*u) by rfl,he,mul_one]
    simp only [rayPt,Complex.ofReal_exp]
  have hρc:ContinuousOn ρ (Ioo 0 s):=continuous_re.comp_continuousOn (hWc.mono hSub)
  have hQc:ContinuousOn Q (Ioo 0 s):=(hWc.mono hSub).div
    (continuous_ofReal.comp_continuousOn hρc) hρ0
  have hProj₁:MapsTo Prod.fst (Ioo (0:ℝ) s×ˢ Icc (0:ℝ) 1) (Ioo 0 s):=fun _ hz=>hz.1
  have hρp:ContinuousOn (fun p:ℝ×ℝ=>(ρ p.1:ℂ)) (Ioo 0 s×ˢ Icc 0 1):=
    (continuous_ofReal.comp_continuousOn hρc).comp continuous_fst.continuousOn hProj₁
  have hQp:ContinuousOn (fun p:ℝ×ℝ=>Q p.1) (Ioo 0 s×ˢ Icc 0 1):=
    hQc.comp continuous_fst.continuousOn hProj₁
  have hvp:ContinuousOn (fun p:ℝ×ℝ=>(p.2:ℂ)) (Ioo 0 s×ˢ Icc 0 1):=
    (continuous_ofReal.comp continuous_snd).continuousOn
  have hVp:ContinuousOn (fun p:ℝ×ℝ=>V p.1 p.2) (Ioo 0 s×ˢ Icc 0 1):=
    ((continuousOn_const.sub hvp).mul hQp).add hvp
  have hHc:ContinuousOn (fun p:ℝ×ℝ=>H p.1 p.2) (Ioo 0 s×ˢ Icc 0 1):=
    Ch.chi_cont.comp (continuousOn_const.prodMk (((hρp.mul hVp).cexp).mul_const _))
      (fun p hp=>hTarget p.1 p.2 hp.1 hp.2)
  obtain ⟨b',hb'Fix,hb'J,hLand⟩:=periodic_ray_lands hd Ch hc hu (m:=1) one_pos (by simpa using huP)
  have hUni:=angular_landing_uniform hd Ch hc hu hK hKR hLand
  have hFull:TendstoUniformlyOn H (fun _=>b') (𝓝[>]0) (Icc 0 1):=by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards[hρlim.eventually (Metric.tendstoUniformlyOn_iff.1 hUni ε hε),Ioo_mem_nhdsGT hs] with t ht hs'
    intro v hv
    exact ht (V t v) (hVK t v hs' hv)
  have hbLim:Tendsto (fun t=>H t 0) (𝓝[>]0) (𝓝 b'):=hFull.tendsto_at (by norm_num: (0:ℝ)∈Icc 0 1)
  have hMem:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 s:=Ioo_mem_nhdsGT hs
  have hbEq:b=b':=tendsto_nhds_unique hLim
    (hbLim.congr' (hMem.mono fun t ht=>hH0 t ht))
  refine ⟨u,W,s,ρ,H,hu,huP,hs,hsr,hWc,fun t ht=>(hW t ht).2,hWlim,hρlim,hbEq.symm ▸ hLand,hHc,?_,fun t ht v hv=>hOutside t v ht hv,hbEq.symm ▸ hFull⟩
  exact fun t ht=>⟨hρ t ht,hH0 t ht,hH1 t ht⟩

end GeneralMultibrot.ActualPrimitiveInvariantMarkedLogHomotopy
