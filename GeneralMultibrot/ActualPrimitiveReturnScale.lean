/-
Exact physical normalization scale of a degree-d polynomial-like
return, from its genuine source and target disk coordinates.
The chart-radius comparability needed for a compact normalized
return family is the remaining uniform geometric input.
-/
module
public import GeneralMultibrot.ActualPrimitiveCenterRadius
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.RigidityQuantitative GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open scoped BigOperators Polynomial
namespace GeneralMultibrot.ActualPrimitiveReturnScale
set_option maxHeartbeats 2500000

/-- The actual order-d coefficient of the true parameter's return,
written with the chosen global normalized-critical polynomial scale. -/
theorem actual_return_taylor_jet {d n:ℕ}(hd:2≤d)(c σ:ℂ)
    (hσ:σ^(d-1)=(d:ℂ)^n):
    ∃Q:ℂ[X],∀w:ℂ,(criticalIter d c)^[n+1] w=
      criticalOrbit d c (n+1)+((scalePolynomial d n σ).eval c)^(d-1)*w^d+
        w^(d+1)*Q.eval w:=by
  obtain ⟨Q,hQ⟩:=returnPolynomial_jet d (by omega:1≤d) c n
  have hs:((scalePolynomial d n σ).eval c)^(d-1)=firstJetCoeff d c n:=by
    rw [actual_scale_power d n hd σ c hσ,coeff_returnPolynomial d (by omega:1≤d)]
  have hEq:∀j:ℕ,criticalValue d c j=criticalOrbit d c j:=by
    intro j;induction j with
    | zero=>rfl
    | succ j ih=>rw [criticalValue,criticalOrbit_succ,ih]
  refine ⟨Q,fun w=>?_⟩
  have he:=congrArg (Polynomial.eval w) hQ
  rw [eval_returnPolynomial_iterate] at he
  have hIter:criticalIter d c=(fun z:ℂ=>z^d+c):=funext (fun z=>by rw [criticalIter])
  rw [hIter]
  simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X,hEq,←hs] using he

/-- Exact actual analytic relation between the derivative of each
Riemann chart and the order-d normalization scale. In particular
no Taylor truncation estimate is a premise. -/
theorem actual_return_chart_scale {d n:ℕ}(hd:2≤d){c σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n)(L:LittleReturn d c (n+1))
    (C₁:DiskCoordinates L.U 0)(C₂:DiskCoordinates L.V ((criticalIter d c)^[n+1] 0))
    {ω:ℂ}(hω:‖ω‖=1)
    (hNormal:∀z∈ball (0:ℂ) 1,
      C₂.ψ ((criticalIter d c)^[n+1] (C₁.φ z))=ω*z^d):
    ((scalePolynomial d n σ).eval c)^(d-1)*(deriv C₁.φ 0)^d=
      ω*deriv C₂.φ 0:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n+1]
  let A:ℂ:=(scalePolynomial d n σ).eval c
  let U:=dslope C₁.φ 0
  let V:=dslope C₂.φ 0
  have h0:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self one_pos
  have hD₁:C₁.φ 0=0:=C₁.φ0
  have hD₂:C₂.φ 0=F 0:=C₂.φ0
  have hU:ContinuousAt U 0:=continuousAt_dslope_same.2 (C₁.φd.differentiableAt (isOpen_ball.mem_nhds h0))
  have hV:ContinuousAt V 0:=continuousAt_dslope_same.2 (C₂.φd.differentiableAt (isOpen_ball.mem_nhds h0))
  have hU0:U 0=deriv C₁.φ 0:=dslope_same _ _
  have hV0:V 0=deriv C₂.φ 0:=dslope_same _ _
  have hUZ(z:ℂ):C₁.φ z=z*U z:=by
    simpa only [sub_zero,hD₁,smul_eq_mul] using (sub_smul_dslope C₁.φ 0 z).symm
  have hVZ(z:ℂ):C₂.φ z=F 0+z*V z:=by
    have he:=sub_smul_dslope C₂.φ 0 z
    rw [sub_zero,hD₂,smul_eq_mul] at he
    linear_combination -he
  obtain ⟨Q,hQ⟩:=actual_return_taylor_jet hd c σ hσ
  have hQ'(z:ℂ):F z=F 0+A^(d-1)*z^d+z^(d+1)*Q.eval z:=hQ z
  let M(z:ℂ):ℂ:=A^(d-1)*(U z)^d+z*(U z)^(d+1)*Q.eval (C₁.φ z)
  let R(z:ℂ):ℂ:=ω*V (ω*z^d)
  have hLeft(z:ℂ):F (C₁.φ z)-F 0=z^d*M z:=by
    rw [hQ',hUZ]
    dsimp [M]
    rw [hUZ z,mul_pow,mul_pow,pow_succ z d]
    ring
  have hRight(z:ℂ):C₂.φ (ω*z^d)-F 0=z^d*R z:=by
    rw [hVZ]
    dsimp [R]
    ring
  have hEq:∀ᶠ z in 𝓝[≠] (0:ℂ),M z=R z:=by
    filter_upwards [(isOpen_ball.eventually_mem h0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hne
    change z≠0 at hne
    have he:F (C₁.φ z)=C₂.φ (ω*z^d):=by
      rw [←hNormal z hz]
      exact (C₂.left _ (L.maps (C₁.φb.mapsTo hz))).symm
    have hh:(z^d)*M z=(z^d)*R z:=(hLeft z).symm.trans ((congrArg (fun x=>x-F 0) he).trans (hRight z))
    exact mul_left_cancel₀ (pow_ne_zero _ hne) hh
  have hM:ContinuousAt M 0:=by
    dsimp [M]
    have hQφ:ContinuousAt (fun z:ℂ=>Q.eval (C₁.φ z)) 0:=Q.continuous.continuousAt.comp
      (C₁.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds h0))
    exact (continuousAt_const.mul (hU.pow _)).add ((continuousAt_id.mul (hU.pow _)).mul hQφ)
  have hJ:ContinuousAt (fun z:ℂ=>ω*z^d) 0:=by fun_prop
  have hJ0:ω*(0:ℂ)^d=0:=by rw [zero_pow (by omega:d≠0),mul_zero]
  have hR:ContinuousAt R 0:=by
    dsimp [R]
    apply continuousAt_const.mul
    have hV':ContinuousAt V (ω*(0:ℂ)^d):=by rw [hJ0];exact hV
    exact ContinuousAt.comp (f:=fun z:ℂ=>ω*z^d) (g:=V) hV' hJ
  have he:M 0=R 0:=tendsto_nhds_unique (hM.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hEq.mono fun _ h=>h.symm))
  simpa only [M,R,zero_mul,mul_zero,add_zero,hJ0,hU0,hV0] using he

/-- Uniform actual normal-form source/target chart ratio and
critical-value radius bound imply an explicit true bound for
the normalized-critical polynomial. All quantities belong to
the very same parameter and true return. -/
theorem actual_normalized_value_bound_from_charts {d n:ℕ}(hd:2≤d){c σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n)(L:LittleReturn d c (n+1))
    (C₁:DiskCoordinates L.U 0)(C₂:DiskCoordinates L.V ((criticalIter d c)^[n+1] 0))
    {ω:ℂ}(hω:‖ω‖=1)
    (hNormal:∀z∈ball (0:ℂ) 1,
      C₂.ψ ((criticalIter d c)^[n+1] (C₁.φ z))=ω*z^d)
    {K C:ℝ}(hK:0≤K)(hC:0≤C)
    (hRatio:‖deriv C₂.φ 0‖≤K*‖deriv C₁.φ 0‖)
    (hValue:‖criticalOrbit d c (n+1)‖≤C*‖deriv C₁.φ 0‖):
    ‖(normalizedCriticalPolynomial d n σ).eval c‖^(d-1)≤C^(d-1)*K:=by
  let a:=‖(scalePolynomial d n σ).eval c‖
  let r:=‖deriv C₁.φ 0‖
  have hr:0 < r:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
    C₁.φd C₁.φb.injOn (mem_ball_self one_pos))
  have he:=congrArg norm (actual_return_chart_scale hd hσ L C₁ C₂ hω hNormal)
  simp only [norm_mul,norm_pow,hω,one_mul] at he
  change a^(d-1)*r^d=‖deriv C₂.φ 0‖ at he
  have hAr:(a*r)^(d-1)≤K:=by
    apply le_of_mul_le_mul_right ?_ hr
    rw [mul_pow,mul_assoc,←pow_succ r,show d-1+1=d by omega,he]
    exact hRatio
  rw [normalizedCriticalPolynomial_eval,norm_mul]
  calc
    _≤(a*(C*r))^(d-1):=pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hValue (norm_nonneg _)) _
    _=C^(d-1)*(a*r)^(d-1):=by rw [show a*(C*r)=C*(a*r) by ring,mul_pow]
    _≤_:=mul_le_mul_of_nonneg_left hAr (pow_nonneg hC _)

end GeneralMultibrot.ActualPrimitiveReturnScale

namespace GeneralMultibrot.ActualPrimitiveReturnScale
open GeneralMultibrot.UnboundedChartDistortion

/-- A normalized little return has critical value uniformly bounded
as soon as the ACTUAL little filled set stays in a fixed inner disk
of its actual source chart. No comparability of source and target
conformal radii is assumed; trapped orbit invariance and a maximizing
point give the necessary stronger ratio with the actual little scale.
This is independent of the ambient absolute period. -/
theorem actual_normalized_value_bound_from_trapped_source
    {d n:ℕ}(hd:2≤d){c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    (L:LittleReturn d c (n+1))
    (C₁:DiskCoordinates L.U 0)(C₂:DiskCoordinates L.V ((criticalIter d c)^[n+1] 0))
    {ω:ℂ}(hω:‖ω‖=1)
    (hNormal:∀z∈ball (0:ℂ) 1,
      C₂.ψ ((criticalIter d c)^[n+1] (C₁.φ z))=ω*z^d)
    (h0:(0:ℂ)∈littleFill L)
    {ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ < 1)
    (hInner:∀z∈littleFill L,‖C₁.ψ z‖≤ρ):
    ‖(normalizedCriticalPolynomial d n σ).eval c‖^(d-1)≤
      8*((1-ρ)^2)⁻¹^d:=by
  classical
  let K:=littleFill L
  let F:ℂ→ℂ:=(criticalIter d c)^[n+1]
  let P:=F 0
  let a:=‖(scalePolynomial d n σ).eval c‖
  let r:=‖deriv C₁.φ 0‖
  let t:=‖deriv C₂.φ 0‖
  let M:=((1-ρ)^2)⁻¹
  have hM:0 < M:=inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hρ1))
  have hr:0 < r:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
    C₁.φd C₁.φb.injOn (mem_ball_self one_pos))
  have hKc:IsCompact K:=littleFill_isCompact L
  have hKU:K⊆L.U:=littleFill_subset_U L
  have hPK:P∈K:=littleFill_return_invariant L h0
  obtain ⟨x,hx,hMx⟩:=hKc.exists_isMaxOn ⟨0,h0⟩ (C₁.ψd.continuousOn.mono hKU).norm
  let u:=‖C₁.ψ x‖
  have hu:0≤u:=norm_nonneg _
  have huρ:u≤ρ:=hInner x hx
  have hU(z:ℂ)(hz:z∈K):‖C₁.ψ z‖≤u:=hMx hz
  have hR(z:ℂ)(hz:z∈K):‖z‖≤r*u*M:=by
    have hW:=hInner z hz
    have hg:=UnboundedKoebeGrowth.growth C₁.φd C₁.φb.injOn (hW.trans_lt hρ1)
    rw [C₁.left _ (hKU hz),C₁.φ0,sub_zero] at hg
    have hDen:0 < (1-‖C₁.ψ z‖)^2:=sq_pos_of_pos (sub_pos.mpr (hW.trans_lt hρ1))
    have hDen':(1-ρ)^2≤(1-‖C₁.ψ z‖)^2:=pow_le_pow_left₀ (sub_nonneg.mpr hρ1.le) (by linarith) _
    calc
      _≤r*‖C₁.ψ z‖/(1-‖C₁.ψ z‖)^2:=hg
      _≤r*u/(1-ρ)^2:=div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hU z hz) hr.le)
        (sq_pos_of_pos (sub_pos.mpr hρ1)) hDen'
      _=_:=by dsimp [M];rw [div_eq_mul_inv]
  have hB:‖(normalizedCriticalPolynomial d n σ).eval c‖=a*‖P‖:=by
    rw [normalizedCriticalPolynomial_eval,norm_mul]
    rfl
  by_cases hu0:u=0
  · have hP0:‖P‖=0:=le_antisymm (by simpa only [hu0,mul_zero,zero_mul] using hR P hPK) (norm_nonneg _)
    rw [hB,hP0,mul_zero,zero_pow (by omega:d-1≠0)]
    exact mul_nonneg (by norm_num) (pow_nonneg hM.le _)
  have huP:0 < u:=lt_of_le_of_ne hu (Ne.symm hu0)
  have hFxK:F x∈K:=littleFill_return_invariant L hx
  have hFxV:F x∈L.V:=L.maps (hKU hx)
  have hNorm:C₂.ψ (F x)=ω*(C₁.ψ x)^d:=by
    have he:=hNormal (C₁.ψ x) (C₁.ψb.mapsTo (hKU hx))
    rwa [C₁.left _ (hKU hx)] at he
  have hNormN:‖C₂.ψ (F x)‖=u^d:=by rw [hNorm,norm_mul,hω,one_mul,norm_pow]
  have hLower:=schlicht_difference_lower (C₂.φd.analyticOnNhd isOpen_ball) C₂.φb.injOn
    (C₂.ψb.mapsTo hFxV)
  rw [C₂.left _ hFxV,C₂.φ0,hNormN] at hLower
  have hDist:‖F x-P‖≤2*r*u*M:=by
    exact (norm_sub_le _ _).trans (by linarith [hR (F x) hFxK,hR P hPK])
  have hRatio:u^d*t≤8*r*u*M:=by linarith [hLower.trans hDist]
  have he:=congrArg norm (actual_return_chart_scale hd hσ L C₁ C₂ hω hNormal)
  simp only [norm_mul,norm_pow,hω,one_mul] at he
  change a^(d-1)*r^d=t at he
  have hPow:(a*r*u)^(d-1)≤8*M:=by
    apply le_of_mul_le_mul_right ?_ (mul_pos hr huP)
    have hh:(a*r*u)^(d-1)*(r*u)=u^d*(a^(d-1)*r^d):=by
      rw [mul_pow,mul_pow,show r^d=r^(d-1)*r by rw [←pow_succ, Nat.sub_add_cancel (by omega:1≤d)],
        show u^d=u^(d-1)*u by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]]
      ring
    rw [hh,he]
    exact hRatio.trans_eq (by ring)
  have hVal:‖(normalizedCriticalPolynomial d n σ).eval c‖≤(a*r*u)*M:=by
    rw [hB]
    exact (mul_le_mul_of_nonneg_left (hR P hPK) (norm_nonneg _)).trans_eq (by ring)
  have hPowB:=pow_le_pow_left₀ (norm_nonneg _) hVal (d-1)
  have hLast:((a*r*u)*M)^(d-1)≤(8*M)*M^(d-1):=by
    rw [mul_pow];exact mul_le_mul_of_nonneg_right hPow (pow_nonneg hM.le _)
  refine hPowB.trans (hLast.trans_eq ?_)
  change (8*M)*M^(d-1)=8*M^d
  rw [show M^d=M^(d-1)*M by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]]
  ring

/-- Target inner-disk cutoff is enough; the actual power normal
form and forward invariant little fill give source cutoff. -/
theorem actual_normalized_value_bound_from_trapped_target
    {d n:ℕ}(hd:2≤d){c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    (L:LittleReturn d c (n+1))
    (C₁:DiskCoordinates L.U 0)(C₂:DiskCoordinates L.V ((criticalIter d c)^[n+1] 0))
    {ω:ℂ}(hω:‖ω‖=1)
    (hNormal:∀z∈ball (0:ℂ) 1,
      C₂.ψ ((criticalIter d c)^[n+1] (C₁.φ z))=ω*z^d)
    (h0:(0:ℂ)∈littleFill L)
    {ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ < 1)
    (hInner:∀z∈littleFill L,‖C₂.ψ z‖≤ρ^d):
    ‖(normalizedCriticalPolynomial d n σ).eval c‖^(d-1)≤
      8*((1-ρ)^2)⁻¹^d:=by
  apply actual_normalized_value_bound_from_trapped_source hd hσ L C₁ C₂ hω hNormal h0 hρ hρ1
  intro z hz
  have he:=hNormal (C₁.ψ z) (C₁.ψb.mapsTo (littleFill_subset_U L hz))
  rw [C₁.left _ (littleFill_subset_U L hz)] at he
  have hh:=hInner _ (littleFill_return_invariant L hz)
  rw [he,norm_mul,hω,one_mul,norm_pow] at hh
  exact le_of_pow_le_pow_left₀ (by omega:d≠0) hρ hh

end GeneralMultibrot.ActualPrimitiveReturnScale
