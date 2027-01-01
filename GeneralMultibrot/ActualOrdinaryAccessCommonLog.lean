/- A single true exterior logarithm simultaneously calibrates every
physical Böttcher ray ending on a compact full subcontinuum. Literal
low lifts, not just circular labels, retain one-turn order. -/
module
public import GeneralMultibrot.ActualDLOrdinaryGlobalOrder
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.CanonicalUniversalEndMarking
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDLOrdinaryGlobalOrder GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ActualAKLSExteriorArcOrder GeneralMultibrot.ArcOrder
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualOrdinaryAccessCommonLog
set_option maxHeartbeats 4200000

/-- In a genuine normalized exterior logarithm, the difference from
the original logarithmic variable converges to one COMMON value as
the real coordinate tends to infinity, uniformly in the imaginary
coordinate. No independent angular lift choice is made. -/
theorem actual_exterior_common_log_at_infinity {F:ℂ→ℂ}{a:ℂ}
    (hFd:DifferentiableOn ℂ F exterior)(hFn:∀w∈exterior,F w≠0)
    (ha:a≠0)(hRatio:Tendsto (fun z=>F z/z) (cobounded ℂ) (𝓝 a)):
    ∃L:ℂ→ℂ,∃b:ℂ,DifferentiableOn ℂ L half∧
      (∀z∈half,exp (L z)=F (exp z))∧
      (∀z∈half,L (z+2*π*I)=L z+2*π*I)∧
      Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b):=by
  obtain ⟨L,hLd,hLE,hLp⟩:=exterior_log_increment hFd hFn ha hRatio
  have hLE':∀z∈half,exp (L z)=F (exp z):=fun z hz=>by simpa using hLE z hz
  let q:ℂ→ℂ:=fun z=>F (exp z)/exp z/a
  have hT:Tendsto q (comap re atTop) (𝓝 1):=by
    have H: Tendsto q (comap re atTop) (𝓝 (a/a)) :=
      (hRatio.comp tendsto_exp_comap_re_atTop).div_const a
    rwa[div_self ha] at H
  obtain ⟨R,hR⟩:=eventually_atTop.1 (eventually_comap.1
    (hT.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)))
  let r:=max 1 R
  let S:Set ℂ:=re ⁻¹'Ioi r
  have hSub:S⊆half:=fun z hz=>lt_of_lt_of_le (show 0<r from zero_lt_one.trans_le (le_max_left _ _)) hz.le
  have hSc:Convex ℝ S:=(convex_Ioi r).linear_preimage Complex.reLm
  have hx:((r+1:ℝ):ℂ)∈S:=by change r<(r+1:ℝ);linarith
  have hQs:∀z∈S,q z∈slitPlane:=fun z hz=>hR z.re ((le_max_right _ _).trans hz.le) z rfl
  have hQd:DifferentiableOn ℂ q S:=by
    unfold q
    exact (((hFd.comp differentiable_exp.differentiableOn
      (fun z hz=>exp_half_exterior (hSub hz))).div differentiable_exp.differentiableOn
      (fun _ _=>exp_ne_zero _)).div_const _)
  let l:ℂ→ℂ:=fun z=>log (q z)+log a
  have hLc:ContinuousOn l S:=by
    intro z hz
    exact ((continuousAt_clog (hQs z hz)).comp_continuousWithinAt (hQd z hz).continuousWithinAt).add_const _
  have hE:∀z∈S, exp (L z-z)=exp (l z):=by
    intro z hz
    rw[exp_sub,hLE' _ (hSub hz)]
    dsimp[l,q]
    rw[exp_add,exp_log (slitPlane_ne_zero (hQs z hz)),exp_log ha]
    dsimp[q]
    field_simp
  let x:ℂ:=((r+1:ℝ):ℂ)
  let b:ℂ:=L x-x-l x+log a
  have hEq:∀z∈S,L z-z=log (q z)+b:=by
    intro z hz
    have H:=CanonicalWinding.log_unique hSc.isPreconnected
      ((hLd.mono hSub).continuousOn.sub continuousOn_id) hLc hE hx hz
    dsimp[b,l] at H ⊢
    linear_combination H
  have hS:∀ᶠ z in comap re atTop,z∈S:=by
    exact (show ∀ᶠ z:ℂ in comap re atTop,r<z.re from tendsto_comap.eventually_gt_atTop r)
  have hLlim:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b):=by
    have H: Tendsto (fun z=>log (q z)+b) (comap re atTop) (𝓝 (log (1:ℂ)+b)):=
      (hT.clog one_mem_slitPlane).add_const b
    rw[log_one,zero_add] at H
    exact H.congr' (hS.mono fun z hz=>(hEq z hz).symm)
  exact ⟨L,b,hLd,hLE',hLp,hLlim⟩

theorem actual_ordinary_composite_exterior_log {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)
    (hKG:K⊆filledJuliaSet d c):
    ∃L:ℂ→ℂ,∃b:ℂ,DifferentiableOn ℂ L half∧
      (∀z∈half,exp (L z)=θ (globalChi d hd c (exp z)))∧
      (∀z∈half,L (z+2*π*I)=L z+2*π*I)∧
      Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b):=by
  let G:=actual_global_exterior_pair hd hc
  let F:=θ∘globalChi d hd c
  have hMap:MapsTo (globalChi d hd c) exterior Kᶜ:=fun z hz hk=>G.phi_maps hz (hKG hk)
  obtain ⟨a,ha,hA⟩:=theta_principal_ratio E hK
  have hχP:Tendsto (fun z=>globalChi d hd c z/z) (cobounded ℂ) (𝓝 1):=by
    have H:=(RigidityExteriorNormalization.globalChi_principal_normalization d hd hc).mul
      (show Tendsto (fun z:ℂ=>z⁻¹) (cobounded ℂ) (𝓝 0) from tendsto_inv₀_cobounded)
    have H':Tendsto (fun z:ℂ=>1+(globalChi d hd c z-z)*z⁻¹) (cobounded ℂ) (𝓝 1):=by simpa using H.const_add 1
    refine H'.congr' ?_
    filter_upwards[eventually_ne_zero_cobounded] with z hz
    field_simp
    <;> ring
  have hF:Tendsto (fun z=>F z/z) (cobounded ℂ) (𝓝 a):=by
    have H:= (hA.comp G.phi_far).mul hχP
    rw[mul_one] at H
    refine H.congr' ?_
    filter_upwards[G.phi_far.eventually eventually_ne_zero_cobounded] with z hz
    change θ (globalChi d hd c z)/globalChi d hd c z*(globalChi d hd c z/z)=θ (globalChi d hd c z)/z
    field_simp
  exact actual_exterior_common_log_at_infinity (E.theta_diff.comp G.phi_diff hMap)
    (fun z hz=>norm_ne_zero_iff.1 (zero_lt_one.trans (E.theta_maps (hMap hz))).ne') ha hF

/-- Every actual landed ray gives a literal endpoint of the common
exterior logarithm. Its real angle agrees with the true ordinary
boundary access; no boundary extension on other angles is needed. -/
theorem actual_common_ordinary_log_ray_limit {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ L:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)
    (hKG:K⊆filledJuliaSet d c)
    (hLd:DifferentiableOn ℂ L half)(hLE:∀z∈half,exp (L z)=θ (globalChi d hd c (exp z)))
    {A:ℝ}(hA:A∈landingAngles d hd c a)(ha:a∈K):
    ∃B:ℝ,Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*A:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*B:ℝ)*I)) :=by
  let γ:=completedRay hd c A a
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 a):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  obtain ⟨u,hu,hU,_⟩:=actual_landed_arc_direction E hK (completedRay_continuous hd hc hAL)
    (by simpa[γ,completedRay,extendLanding] using ha)
    (fun t ht=>by
      intro h
      have hG:=greenPotential_zero_of_mem_filled hd (hKG h)
      rw[completedRay_green hd hc hAL t ht.1.le] at hG
      exact ht.1.ne' hG)
  have hRay:∀t:ℝ,0<t→exp ((t:ℂ)+(2*π*A:ℝ)*I)= (Real.exp t:ℂ)*phaseAngle A:=by
    intro t ht
    rw[exp_add,←ofReal_exp,phaseAngle]
  let M:ℝ→ℂ:=fun s=>L ((Real.exp s:ℂ)+(2*π*A:ℝ)*I)
  have hMem(s:ℝ):((Real.exp s:ℂ)+(2*π*A:ℝ)*I)∈half:=by
    change 0<((Real.exp s:ℂ)+(2*π*A:ℝ)*I).re
    simpa only[add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero] using Real.exp_pos s
  have hMc:Continuous M:=hLd.continuousOn.comp_continuous (by fun_prop) hMem
  have hME(s:ℝ):exp (M s)=θ (pr d hd c A s):=by
    change exp (L ((Real.exp s:ℂ)+(2*π*A:ℝ)*I))=_
    rw[hLE _ (hMem s),hRay _ (Real.exp_pos _)]
    rfl
  have hU':Tendsto (fun s=>θ (pr d hd c A s)) atBot (𝓝 u):=by
    have h':Tendsto (fun t=>θ (physicalStrip hd c (t,A))) (𝓝[>]0) (𝓝 u):=
      hU.congr' (by
        filter_upwards[self_mem_nhdsWithin] with t ht
        have ht':0<t:=ht
        simp [Function.comp_def,completedRay,extendLanding,ht'])
    simpa only[pr,physicalStrip_eq_angle_ray,Function.comp_def] using h'.comp Real.tendsto_exp_atBot_nhdsGT
  have hNeg:Tendsto (fun s=>exp (M (-s))) atTop (𝓝 u):=
    ((hU'.congr fun s=>(hME s).symm).comp tendsto_neg_atTop_atBot)
  obtain ⟨v,hv,hLim⟩:=ArcOrder.log_tendsto (hMc.comp continuous_neg)
    (norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)) hNeg
  have hvR:v.re=0:=by rw[←Real.exp_eq_one_iff,←norm_exp,hv,hu]
  let B:=v.im/(2*π)
  have hvB:v=((2*π*B:ℝ)*I):=by
    apply Complex.ext
    · simp[hvR]
    · simp only[ofReal_mul,ofReal_ofNat,mul_im,mul_re,I_im,I_re,mul_zero,add_zero,sub_zero,ofReal_re,ofReal_im,mul_one,zero_mul]
      dsimp[B]
      field_simp [Real.two_pi_pos.ne']
  refine ⟨B,?_⟩
  have hL':Tendsto M atBot (𝓝 v):=by simpa [Function.comp_def,neg_neg] using hLim.comp tendsto_neg_atBot_atTop
  have h:=hL'.comp Real.tendsto_log_nhdsGT_zero
  rw[hvB] at h
  exact h.congr' (by
    filter_upwards[self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    change L ((Real.exp (Real.log t):ℂ)+(2*π*A:ℝ)*I)=_
    rw[Real.exp_log ht'])

end GeneralMultibrot.ActualOrdinaryAccessCommonLog
