/- One genuine numerator for the entire finite class-chart family.
A bounded candidate census and order bound m require only a finite
Blaschke product with exponent m at each candidate, not simple
zeros of the limiting external-class equation. -/
module
public import GeneralMultibrot.UnboundedDiskMetric
public import GeneralMultibrot.ActualPrimitiveAnalyticQuotientGluing
public import GeneralMultibrot.ProperExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators ENat ComplexConjugate
open GeneralMultibrot.UnboundedDiskMetric.Pick
namespace GeneralMultibrot.ActualPrimitiveFiniteBlaschkeNumerator
set_option maxHeartbeats 2800000

def finiteBlaschke (g:ℂ→ℂ)(C:Finset ℂ)(m:ℕ)(z:ℂ):ℂ:=
  ∏ x∈C,(φ (g x) (g z))^m

theorem actual_finite_blaschke_properties {U:Set ℂ}(hU:IsOpen U){g:ℂ→ℂ}
    (hg:DifferentiableOn ℂ g U)(hi:InjOn g U)
    (hDisk:MapsTo g U (ball 0 1))(C:Finset ℂ)(hC:∀x∈C,x∈U)(m:ℕ):
    AnalyticOnNhd ℂ (finiteBlaschke g C m) U∧
    (∀z∈U,‖finiteBlaschke g C m z‖≤1)∧
    (∀z∈U,analyticOrderAt (finiteBlaschke g C m) z=if z∈C then (m:ℕ∞) else 0):=by
  classical
  have hSmall:∀z∈U,‖g z‖<1:=fun z hz=>mem_ball_zero_iff.1 (hDisk hz)
  have hφA:∀x∈C,AnalyticOnNhd ℂ (fun z=>φ (g x) (g z)) U:=fun x hx=>
    ((φ_diff (hSmall x (hC x hx))).comp hg hDisk).analyticOnNhd hU
  have hφzero:∀x∈C,∀z∈U,φ (g x) (g z)=0↔z=x:=by
    intro x hx z hz
    have hden:=den_ne (hSmall x (hC x hx)) (hSmall z hz)
    rw[φ,div_eq_zero_iff,or_iff_left hden,sub_eq_zero]
    exact ⟨fun he=>hi hz (hC x hx) he,fun he=>congrArg g he⟩
  have hA:AnalyticOnNhd ℂ (finiteBlaschke g C m) U:=by
    intro z hz
    exact Finset.analyticAt_fun_prod (f := fun x v => φ (g x) (g v)^m) C fun x hx =>
      (hφA x hx z hz).pow m
  have hBound:∀z∈U,‖finiteBlaschke g C m z‖≤1:=by
    intro z hz
    rw[finiteBlaschke,norm_prod]
    apply Finset.prod_le_one₀ (fun x hx=>norm_nonneg _)
    intro x hx
    rw[norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (φ_lt (hSmall x (hC x hx)) (hSmall z hz)).le
  refine ⟨hA,hBound,?_⟩
  intro z hz
  by_cases hzC:z∈C
  · rw[if_pos hzC]
    let A:ℂ→ℂ:=fun v=>g v-g z
    let B:ℂ→ℂ:=fun v=>1-conj (g z)*g v
    let R:ℂ→ℂ:=fun v=>φ (g z) (g v)
    let H:ℂ→ℂ:=fun v=>∏ x∈C.erase z,(φ (g x) (g v))^m
    have hgA:=hg.analyticOnNhd hU z hz
    have hAa:AnalyticAt ℂ A z:=hgA.sub analyticAt_const
    have hBa:AnalyticAt ℂ B z:=analyticAt_const.sub (analyticAt_const.mul hgA)
    have hRa : AnalyticAt ℂ R z := hφA z hzC z hz
    have hGa:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hU hg hi hz
    have hAd:deriv A z≠0:=by
      rw[show deriv A z=deriv g z from ((hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt.sub_const _).deriv]
      exact hGa
    have hAo:analyticOrderAt A z=1:=hAa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp[A]) hAd
    have hBo:analyticOrderAt B z=0:=hBa.analyticOrderAt_eq_zero.2 (den_ne (hSmall z hz) (hSmall z hz))
    have hEq:A=ᶠ[𝓝 z] R*B:=by
      filter_upwards[hU.mem_nhds hz] with v hv
      exact (div_mul_cancel₀ _ (den_ne (hSmall z hz) (hSmall v hv))).symm
    have hRo:analyticOrderAt R z=1:=by
      rw[analyticOrderAt_congr hEq,analyticOrderAt_mul hRa hBa,hBo,add_zero] at hAo
      exact hAo
    have hHa:AnalyticAt ℂ H z:=Finset.analyticAt_fun_prod
      (f := fun x v => φ (g x) (g v)^m) (C.erase z) fun x hx =>
        (hφA x (Finset.mem_of_mem_erase hx) z hz).pow m
    have hHne:H z≠0:=by
      dsimp[H]
      apply Finset.prod_ne_zero_iff.2
      intro x hx
      exact pow_ne_zero _ (fun he=>(Finset.ne_of_mem_erase hx) ((hφzero x (Finset.mem_of_mem_erase hx) z hz).1 he).symm)
    have hHo:analyticOrderAt H z=0:=hHa.analyticOrderAt_eq_zero.2 hHne
    have hP:finiteBlaschke g C m=fun v=>R v^m*H v:=by
      funext v
      dsimp[finiteBlaschke,R,H]
      exact (Finset.mul_prod_erase C (fun x=>φ (g x) (g v)^m) hzC).symm
    rw[hP]
    change analyticOrderAt (R^m*H) z=_
    rw[analyticOrderAt_mul (hRa.pow m) hHa,analyticOrderAt_pow hRa,hRo,hHo]
    simp
  · rw[if_neg hzC]
    apply (hA z hz).analyticOrderAt_eq_zero.2
    dsimp[finiteBlaschke]
    apply Finset.prod_ne_zero_iff.2
    intro x hx
    exact pow_ne_zero _ (fun he=>hzC (by rw[(hφzero x hx z hz).1 he];exact hx))

/-- If the common numerator is genuinely small, some true candidate
is within the specified pseudo-hyperbolic disk. The cardinal bound
and exponent m are degree-only. No repeated root selection with
a period-dependent exponent. -/
theorem actual_finite_blaschke_localizes
    {g:ℂ→ℂ}{C:Finset ℂ}{m:ℕ}(hCount:C.card≤m){z:ℂ}
    {t:ℝ}(ht:0<t)(ht1:t≤1)
    (hSmall:‖finiteBlaschke g C m z‖<t^(m*m)):
    ∃x∈C,‖φ (g x) (g z)‖<t:=by
  by_contra! hFar
  have hP:t^(m*C.card)≤‖finiteBlaschke g C m z‖:=by
    rw[finiteBlaschke,norm_prod,pow_mul]
    have he:(t^m)^C.card=∏ x∈C,t^m:=by simp
    rw[he]
    apply Finset.prod_le_prod₀ (fun _ _=>pow_nonneg ht.le _)
    intro x hx
    rw[norm_pow]
    exact pow_le_pow_left₀ ht.le (hFar x hx) _
  have hk:m*C.card≤m*m:=Nat.mul_le_mul_left _ hCount
  have hT:t^(m*m)≤t^(m*C.card):=by
    rw[show m*m=m*C.card+(m*m-m*C.card) by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) (pow_le_one₀ ht.le ht1)
  exact not_le_of_gt hSmall (hT.trans hP)
end GeneralMultibrot.ActualPrimitiveFiniteBlaschkeNumerator
