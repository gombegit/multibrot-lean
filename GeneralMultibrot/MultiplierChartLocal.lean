/-
Local normalized root coordinate for an analytic function of exact finite vanishing order.
Applied below to the actual attracting multiplier at its centers.
-/
module

public import GeneralMultibrot.MultiplierCenterOrder
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

open Set Filter Topology Metric Function Complex

namespace GeneralMultibrot

/-- Any analytic function with zero of exact order k>0 has a local injective analytic
coordinate ψ with f(ψ ζ)=ζ^k. The image can be constrained to any given neighborhood. -/
theorem exists_local_root_chart {f : ℂ→ℂ} {c : ℂ} {k : ℕ}
    (hk : 0<k) (hf : AnalyticAt ℂ f c) (horder : analyticOrderAt f c=(↑k:ℕ∞))
    {U : Set ℂ} (hU : U∈𝓝 c) :
    ∃ (r : ℝ) (ψ : ℂ→ℂ), 0<r ∧ ψ 0=c ∧ deriv ψ 0≠0 ∧
      AnalyticOnNhd ℂ ψ (ball 0 r) ∧ MapsTo ψ (ball 0 r) U ∧
        InjOn ψ (ball 0 r) ∧ ∀ ζ∈ball (0:ℂ) r,f (ψ ζ)=ζ^k := by
  obtain ⟨G,hG,hG0,hfactor⟩ := (hf.analyticOrderAt_eq_natCast).1 horder
  let u₀ : ℂ := (G c)^((k:ℂ)⁻¹)
  have hu₀ : u₀^k=G c := Complex.cpow_nat_inv_pow _ hk.ne'
  have hu₀ne : u₀≠0 := by
    intro h
    rw [h,zero_pow hk.ne'] at hu₀
    exact hG0 hu₀.symm
  let P : ℂ→ℂ := fun u=>u^k
  have hPa : AnalyticAt ℂ P u₀ := analyticAt_id.pow k
  have hPd : deriv P u₀≠0 := by
    rw [show deriv P u₀ = (k:ℂ)*u₀^(k-1) from (hasDerivAt_pow k u₀).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hu₀ne)
  let R := hPa.hasStrictDerivAt.localInverse P (deriv P u₀) u₀ hPd
  have hR : AnalyticAt ℂ R (G c) := by
    rw [← hu₀]
    exact hPa.analyticAt_localInverse hPd
  have hR0 : R (G c)=u₀ := by
    rw [← hu₀]
    exact (hPa.hasStrictDerivAt.eventually_left_inverse hPd).self_of_nhds
  have hRi : ∀ᶠ w in 𝓝 (G c), (R w)^k=w := by
    rw [← hu₀]
    exact hPa.hasStrictDerivAt.eventually_right_inverse hPd
  let F : ℂ→ℂ := fun t=>(t-c)*R (G t)
  have hRG : AnalyticAt ℂ (fun t=>R (G t)) c := AnalyticAt.comp (f:=G) hR hG
  have hFa : AnalyticAt ℂ F c := (analyticAt_id.sub analyticAt_const).mul hRG
  have hF0 : F c=0 := by simp [F]
  have hFd : deriv F c=u₀ := by
    have hder := ((hasDerivAt_id' c).sub_const c).fun_mul hRG.differentiableAt.hasDerivAt
    simpa [F,hR0] using hder.deriv
  have hFdne : deriv F c≠0 := hFd ▸ hu₀ne
  have hFpow : ∀ᶠ t in 𝓝 c, f t=(F t)^k := by
    filter_upwards [hfactor,hG.continuousAt.eventually hRi] with t ht hrt
    change f t = (t-c)^k * G t at ht
    change f t = ((t-c)*R (G t))^k
    rw [ht,mul_pow,hrt]
  let ψ := hFa.hasStrictDerivAt.localInverse F (deriv F c) c hFdne
  have hψ : AnalyticAt ℂ ψ 0 := hF0 ▸ hFa.analyticAt_localInverse hFdne
  have hψ0 : ψ 0=c := hF0 ▸ (hFa.hasStrictDerivAt.eventually_left_inverse hFdne).self_of_nhds
  have hψd : HasStrictDerivAt ψ (deriv F c)⁻¹ 0 := hF0 ▸ hFa.hasStrictDerivAt.to_localInverse hFdne
  have hψder : deriv ψ 0≠0 := by rw [hψd.hasDerivAt.deriv]; exact inv_ne_zero hFdne
  have hψright : ∀ᶠ ζ in 𝓝 (0:ℂ), F (ψ ζ)=ζ :=
    hF0 ▸ hFa.hasStrictDerivAt.eventually_right_inverse hFdne
  have hpull : ∀ᶠ ζ in 𝓝 (0:ℂ), ψ ζ∈U ∧ f (ψ ζ)=(F (ψ ζ))^k := by
    have hU' : U ∈ 𝓝 (ψ 0) := by rwa [hψ0]
    have h1 : ∀ᶠ t in 𝓝 (0:ℂ), ψ t∈U := hψ.continuousAt.preimage_mem_nhds hU'
    exact h1.and (hψ.continuousAt.eventually (by simpa [hψ0] using hFpow))
  have hAll : ∀ᶠ ζ in 𝓝 (0:ℂ), AnalyticAt ℂ ψ ζ ∧ ψ ζ∈U ∧ f (ψ ζ)=ζ^k ∧ F (ψ ζ)=ζ := by
    filter_upwards [hψ.eventually_analyticAt,hpull,hψright] with t ht htu htr
    exact ⟨ht,htu.1,by rw [htu.2,htr],htr⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.1 hAll
  refine ⟨r,ψ,hr,hψ0,hψder,fun ζ hz=>(hball ζ hz).1,fun ζ hz=>(hball ζ hz).2.1,?_,
    fun ζ hz=>(hball ζ hz).2.2.1⟩
  intro x hx y hy he
  rw [← (hball x hx).2.2.2,← (hball y hy).2.2.2,he]

/-- Local multiplier root chart at every actual degree-d exact center. -/
theorem local_multiplier_chart_at_center {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) :
    ∃ (r : ℝ) (ψ : ℂ→ℂ), 0<r ∧ ψ 0=c ∧ deriv ψ 0≠0 ∧
      AnalyticOnNhd ℂ ψ (ball 0 r) ∧
      MapsTo ψ (ball 0 r) (connectedComponentIn (hyperbolicLocus d) c) ∧
      InjOn ψ (ball 0 r) ∧ ∀ ζ∈ball (0:ℂ) r,attractingMultiplier d p (ψ ζ)=ζ^(d-1) := by
  have hcL : c∈attractingPeriodLocus d p := ⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero]; norm_num⟩
  have hcH : c∈hyperbolicLocus d := hc.hasAttractingCycle hd
  exact exists_local_root_chart (by omega : 0<d-1) (analyticAt_attractingMultiplier hd hcL)
    (analyticOrderAt_attractingMultiplier_center hd hc)
    ((isOpen_hyperbolicComponent d c).mem_nhds (mem_connectedComponentIn hcH))

end GeneralMultibrot
