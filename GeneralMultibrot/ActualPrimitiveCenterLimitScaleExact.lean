/- Actual fixed-copy center limit: scaling cannot vanish while a
true normalized compact core has a positive intrinsic size and the
physical core stays in a bounded original plane. A zero-model limit
is therefore an exact period center, not a lower-period root. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterRadius
public import GeneralMultibrot.ActualPrimitiveWeakFixedTrap
public import GeneralMultibrot.ActualPrimitiveCenterLinkedLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveWeakFixedTrap
namespace GeneralMultibrot.ActualPrimitiveCenterLimitScaleExact
set_option maxHeartbeats 2600000

theorem actual_center_of_nonzero_scale_zero_orbit {d n:ℕ}{σ c:ℂ}
    (hA:(scalePolynomial d n σ).eval c≠0)
    (hZ:criticalOrbit d c (n+1)=0):
    IsCenter d c (n+1):=by
  have hP:IsPeriodicPt (criticalIter d c) (n+1) 0:=hZ
  have hMin:=hP.minimalPeriod_pos (by omega:0<n+1)
  have hLe:=hP.minimalPeriod_le (by omega:0<n+1)
  have hEq:Function.minimalPeriod (criticalIter d c) 0=n+1:=by
    by_contra he
    have hi:Function.minimalPeriod (criticalIter d c) 0-1∈Finset.range n:=
      Finset.mem_range.2 (by omega)
    have hz:criticalOrbit d c (Function.minimalPeriod (criticalIter d c) 0)=0:=
      Function.iterate_minimalPeriod
    have hProd:∏j∈Finset.range n,criticalOrbit d c (j+1)=0:=
      Finset.prod_eq_zero hi (by rwa[Nat.sub_add_cancel hMin])
    exact hA (by rw[scalePolynomial_eval,hProd,mul_zero])
  exact ⟨by omega,hEq⟩

theorem actual_center_limit_scale_nonzero
    {ι:Type*}{l:Filter ι}[NeBot l]{d n:ℕ}{σ:ℂ}{c:ι→ℂ}{c₀:ℂ}
    (hLim:Tendsto c l (𝓝 c₀))
    {K:ι→Set ℂ}{b M:ℝ}(hb:0<b)(hM:0<M)
    (hAnchor:∀ᶠ j in l,∃z∈K j,b≤‖z‖)
    (hScale:∀ᶠ j in l,(scalePolynomial d n σ).eval (c j)≠0)
    (hBound:∀ᶠ j in l,∀z∈K j,‖z/(scalePolynomial d n σ).eval (c j)‖≤M):
    (scalePolynomial d n σ).eval c₀≠0:=by
  have hLower:∀ᶠ j in l,b/M≤‖(scalePolynomial d n σ).eval (c j)‖:=by
    filter_upwards[hAnchor,hScale,hBound] with j hj hS hB
    obtain ⟨z,hz,hzN⟩:=hj
    have hP:=hB z hz
    rw[norm_div] at hP
    have hA:0<‖(scalePolynomial d n σ).eval (c j)‖:=norm_pos_iff.2 hS
    have hI:=((div_le_iff₀ hA).1 hP)
    exact (div_le_iff₀ hM).2 (by linarith)
  have hT:Tendsto (fun j=>‖(scalePolynomial d n σ).eval (c j)‖) l
      (𝓝 ‖(scalePolynomial d n σ).eval c₀‖):=
    ((scalePolynomial d n σ).continuous.continuousAt.tendsto.comp hLim).norm
  have hPos:0<‖(scalePolynomial d n σ).eval c₀‖:=(div_pos hb hM).trans_le (ge_of_tendsto hT hLower)
  exact norm_pos_iff.1 hPos

theorem actual_center_limit_from_normalized_critical_value
    {ι:Type*}{l:Filter ι}[NeBot l]{d n:ℕ}{σ:ℂ}{c:ι→ℂ}{c₀:ℂ}
    (hLim:Tendsto c l (𝓝 c₀))(hA:(scalePolynomial d n σ).eval c₀≠0)
    (hZero:Tendsto (fun j=>(normalizedCriticalPolynomial d n σ).eval (c j)) l (𝓝 0)):
    IsCenter d c₀ (n+1):=by
  have hT:=((normalizedCriticalPolynomial d n σ).continuous.continuousAt.tendsto.comp hLim)
  have hZ:(normalizedCriticalPolynomial d n σ).eval c₀=0:=tendsto_nhds_unique hT hZero
  rw[normalizedCriticalPolynomial_eval] at hZ
  exact actual_center_of_nonzero_scale_zero_orbit hA ((mul_eq_zero.1 hZ).resolve_left hA)
end GeneralMultibrot.ActualPrimitiveCenterLimitScaleExact
