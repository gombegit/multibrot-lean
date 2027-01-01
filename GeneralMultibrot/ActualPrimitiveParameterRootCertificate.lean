/- Source-only exact primitive parameter transfer from an actual root census
in the normalized critical-value component. This does not postulate a
chart-radius or parameter diameter bound. The remaining physical task is
to establish the root census on that component, not just on the copy. -/
module
public import GeneralMultibrot.ActualPrimitiveParameterDomain
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
public import GeneralMultibrot.ProperDiskPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Classical BigOperators
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ProperDiskPower
namespace GeneralMultibrot.ActualPrimitiveParameterRootCertificate
set_option maxHeartbeats 3500000

/-- An actual admissible return excludes every earlier critical
orbit zero. Hence a zero of the exact normalized polynomial is
a genuine center of the prescribed exact period (not a zero of
the earlier scaling factors). -/
theorem actual_normalized_zero_is_exact_center {d n:ℕ}(hd:2≤d)
    {c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
    (D:AdmissibleSource d (n+1) c)
    (hzero:(normalizedCriticalPolynomial d n σ).eval c=0):
    IsCenter d c (n+1):=by
  have hEarly(i:ℕ)(hi : 0 < i)(hIn:i<n+1):criticalOrbit d c i≠0:=by
    intro he
    have hMem:criticalOrbit d c i∈((criticalIter d c)^[i]) '' D.E:=
      ⟨0,D.zero,rfl⟩
    exact disjoint_left.1 (D.phase i hi hIn) hMem (he.symm ▸ D.inner D.zero)
  have hσ0:σ≠0:=by
    intro h
    rw[h,zero_pow (by omega:d-1≠0)] at hσ
    exact pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega)) hσ.symm
  have hA:(scalePolynomial d n σ).eval c≠0:=by
    rw[scalePolynomial_eval]
    exact mul_ne_zero hσ0 (Finset.prod_ne_zero_iff.2 fun i hi=>hEarly (i+1) (by omega) (by
      have := Finset.mem_range.1 hi
      omega))
  have hRet:criticalOrbit d c (n+1)=0:=by
    rw[normalizedCriticalPolynomial_eval] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hA
  let p:=Function.minimalPeriod (criticalIter d c) (0:ℂ)
  have hp0:0<p:=(show IsPeriodicPt (criticalIter d c) (n+1) 0 from hRet).minimalPeriod_pos (by omega)
  have hpLe:p≤n+1:=(show IsPeriodicPt (criticalIter d c) (n+1) 0 from hRet).minimalPeriod_le (by omega)
  refine ⟨by omega,le_antisymm hpLe ?_⟩
  by_contra! hpLt
  exact hEarly p hp0 hpLt (Function.iterate_minimalPeriod (f:=criticalIter d c) (x:=(0:ℂ)))

/-- Compact preimage inside the actual polynomial sublevel component.
Taking the intersection with its closure is legitimate only because
the smaller target disk is strictly inside the original disk. -/
theorem actual_component_compact_preimage (P:ℂ[X])(hP:0<P.degree)
    {L:ℝ}(hL:0<L){a:ℂ}{t:ℝ}(ht:t<1):
    IsCompact (domain P L a∩P.eval ⁻¹' closedBall (0:ℂ) (L*t)):=by
  let U:=P.eval ⁻¹' ball (0:ℂ) L
  let Ω:=domain P L a
  let K:=P.eval ⁻¹' closedBall (0:ℂ) (L*t)
  have hU:IsOpen U:=isOpen_ball.preimage P.differentiable.continuous
  have hO:IsOpen Ω:=hU.connectedComponentIn
  have hK:IsCompact K:=(P.isProperMap_eval hP).isCompact_preimage (isCompact_closedBall _ _)
  have hKU:K⊆U:=preimage_mono (closedBall_subset_ball (by nlinarith))
  have hEq:Ω∩K=closure Ω∩K:=by
    ext z
    constructor
    · rintro ⟨hz,hzK⟩;exact ⟨subset_closure hz,hzK⟩
    · rintro ⟨hz,hzK⟩
      have hzU:=hKU hzK
      refine ⟨?_,hzK⟩
      by_contra h
      have hzFr:z∈frontier Ω:=by rw[hO.frontier_eq];exact ⟨hz,h⟩
      exact (TauCeti.frontier_connectedComponentIn_subset_compl hU a hzFr) hzU
  rw[show domain P L a∩P.eval ⁻¹' closedBall (0:ℂ) (L*t)=Ω∩K from rfl,hEq,inter_comm]
  exact hK.inter_right isClosed_closure

/-- The true normalized parameter polynomial is a disk automorphism
in Riemann coordinates if this literal component contains precisely
the simple defining-period center. No general-degree or global
polynomial injectivity is presumed. -/
theorem actual_normalized_chart_from_root_census {d n:ℕ}(hd:2≤d)
    {c:ℂ}(H:HyperbolicMultiplierChart d (n+1) c){σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n){L:ℝ}(hL:0<L)
    (D:DiskCoordinates (domain (normalizedCriticalPolynomial d n σ) L H.center) H.center)
    (hUnique:∀z∈domain (normalizedCriticalPolynomial d n σ) L H.center,
        (normalizedCriticalPolynomial d n σ).eval z=0→z=H.center):
    ∃ω:ℂ,‖ω‖=1∧∀z∈domain (normalizedCriticalPolynomial d n σ) L H.center,
      (normalizedCriticalPolynomial d n σ).eval z=(L:ℂ)*ω*D.ψ z:=by
  let P:=normalizedCriticalPolynomial d n σ
  let Ω:=domain P L H.center
  let U:=ball (0:ℂ) 1
  let g:ℂ→ℂ:=fun z=>P.eval (D.φ z)/(L:ℂ)
  have hL0:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hPD:0<P.degree:=normalizedCriticalPolynomial_degree_pos hd H hσ
  have hCenter:P.eval H.center=0:=(actual_center_normalized_radius hd H hσ).1
  have hgd:DifferentiableOn ℂ g U:=(P.differentiable.differentiableOn.comp D.φd D.φb.mapsTo).div_const _
  have hg0:g 0=0:=by simp [g,D.φ0,hCenter]
  have hMap:MapsTo g U U:=by
    intro z hz
    rw[mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
    exact (div_lt_one hL).2 (mem_ball_zero_iff.1
      (connectedComponentIn_subset (P.eval ⁻¹' ball (0:ℂ) L) H.center (D.φb.mapsTo hz)))
  have hUni:∀z∈U,g z=0→z=0:=by
    intro z hz he
    have h0:P.eval (D.φ z)=0:=(div_eq_zero_iff.mp he).resolve_right hL0
    rw[←D.right z hz,hUnique _ (D.φb.mapsTo hz) h0,D.ψ0]
  have hProper:∀t∈Ioo (0:ℝ) 1,IsCompact (U∩g⁻¹'closedBall 0 t):=by
    intro t ht
    let K:=Ω∩P.eval⁻¹'closedBall (0:ℂ) (L*t)
    have hK:IsCompact K:=actual_component_compact_preimage P hPD hL ht.2
    have he:D.ψ '' K=U∩g⁻¹'closedBall 0 t:=by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨D.ψb.mapsTo hw.1,?_⟩
        change g (D.ψ w)∈closedBall (0:ℂ) t
        unfold g
        rw[mem_closedBall_zero_iff,D.left w hw.1,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le]
        have hw' : P.eval w ∈ closedBall (0:ℂ) (L*t) := hw.2
        exact (div_le_iff₀ hL).2 (by simpa only [mem_closedBall_zero_iff,mul_comm t L] using hw')
      · rintro ⟨hz,hzG⟩
        refine ⟨D.φ z,⟨D.φb.mapsTo hz,?_⟩,D.right z hz⟩
        have h:‖g z‖≤t:=mem_closedBall_zero_iff.1 hzG
        unfold g at h
        rw[norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le] at h
        exact mem_closedBall_zero_iff.2 (by simpa only[mul_comm t L] using (div_le_iff₀ hL).1 h)
    rw[←he]
    exact hK.image_of_continuousOn (D.ψd.continuousOn.mono inter_subset_left)
  obtain ⟨k,hk,ω,hω,hPower⟩:=proper_disk_single_zero_power hgd hMap hg0 hUni hProper
  have hD:deriv g 0≠0:=by
    have hExact: (d:ℝ)*(‖deriv (fun z=>P.eval z) H.center‖*‖deriv H.ψ 0‖)^(d-1)=1:=
      (actual_center_normalized_radius hd H hσ).2
    have hPder:deriv (fun z=>P.eval z) H.center≠0:=by
      intro he
      rw[he,norm_zero,zero_mul,zero_pow (by omega:d-1≠0),mul_zero] at hExact
      norm_num at hExact
    have hPhi:deriv D.φ 0≠0:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball
      D.φd D.φb.injOn (mem_ball_self one_pos)
    have hEq:deriv g 0=(deriv (fun z=>P.eval z) H.center*deriv D.φ 0)/(L:ℂ):=by
      have h1:HasDerivAt (fun z=>P.eval z) (deriv (fun z=>P.eval z) (D.φ 0)) (D.φ 0):=
        P.differentiable.differentiableAt.hasDerivAt
      have h2:=((h1.comp 0 (D.φd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).div_const (L:ℂ)).deriv
      simpa only[g,Function.comp_apply,D.φ0] using h2
    rw[hEq];exact div_ne_zero (mul_ne_zero hPder hPhi) hL0
  have hk1:k=1:=by
    by_contra hk'
    have hk2:1<k:=by omega
    have hEq:g=ᶠ[𝓝 (0:ℂ)]fun z=>ω*z^k:=Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hPower
    have hDer:HasDerivAt (fun z:ℂ=>ω*z^k) (ω*((k:ℂ)*0^(k-1))) 0:=
      ((hasDerivAt_pow k 0).const_mul ω)
    have he:deriv g 0=ω*((k:ℂ)*0^(k-1)):=(hDer.congr_of_eventuallyEq hEq).deriv
    rw[zero_pow (by omega:k-1≠0),mul_zero,mul_zero] at he
    exact hD he
  refine ⟨ω,hω,?_⟩
  intro z hz
  have h:=hPower (D.ψb.mapsTo hz)
  simp only [hk1,pow_one] at h
  change P.eval (D.φ (D.ψ z))/(L:ℂ)=ω*D.ψ z at h
  rw[D.left z hz] at h
  calc P.eval z=(ω*D.ψ z)*(L:ℂ):=(div_eq_iff hL0).1 h
    _=(L:ℂ)*ω*D.ψ z:=by ring

/-- Parameter shrinkage transfer from the actual component root census
and the actual normalized value cap across the whole copy. The needed
root census can be reduced to an admissible source at each zero and
the assertion that its actual exact-period center is the same center. -/
theorem actual_copy_size_from_admissible_root_census {d n:ℕ}(hd:2≤d)
    {c:ℂ}(H:HyperbolicMultiplierChart d (n+1) c){σ:ℂ}
    (hσ:σ^(d-1)=(d:ℂ)^n){B L:ℝ}(hB:0≤B)(hBL:B<L)
    {N:Set ℂ}(hN:IsCompact N)(hConn:IsPreconnected N)(ha:H.center∈N)
    (hVal:∀z∈N,‖(normalizedCriticalPolynomial d n σ).eval z‖≤B)
    (hAd:∀z∈domain (normalizedCriticalPolynomial d n σ) L H.center,
      (normalizedCriticalPolynomial d n σ).eval z=0→Nonempty (AdmissibleSource d (n+1) z))
    (hCensus:∀z∈domain (normalizedCriticalPolynomial d n σ) L H.center,
      IsCenter d z (n+1)→z=H.center):
    ∀u∈N,∀v∈N,‖u-v‖≤
      (2*(d:ℝ)*L*Real.exp (((1+B/L)/(1-B/L))*(1-Real.log (1/4:ℝ))))*
        ‖deriv H.ψ 0‖:=by
  have hL:0<L:=hB.trans_lt hBL
  have hV:∀z∈N,‖(normalizedCriticalPolynomial d n σ).eval z‖<L:=fun z hz=>(hVal z hz).trans_lt hBL
  obtain ⟨_,⟨D⟩⟩:=actual_normalized_parameter_domain hd H hσ hL
  have hUni:∀z∈domain (normalizedCriticalPolynomial d n σ) L H.center,
      (normalizedCriticalPolynomial d n σ).eval z=0→z=H.center:=by
    intro z hz he
    obtain ⟨S⟩:=hAd z hz he
    exact hCensus z hz (actual_normalized_zero_is_exact_center hd hσ S he)
  obtain ⟨ω,hω,hChart⟩:=actual_normalized_chart_from_root_census hd H hσ hL D hUni
  have hSub:=connected_copy_sub_normalized_domain hConn ha hV
  have hBd:∀z∈frontier N,‖D.ψ z‖≤B/L:=by
    intro z hz
    have hzN:z∈N:=hN.isClosed.frontier_subset hz
    have hv:=hVal z hzN
    rw[hChart z (hSub hzN),norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL.le,hω,mul_one] at hv
    exact (le_div_iff₀ hL).2 (by simpa[mul_comm] using hv)
  exact actual_primitive_whole_copy_size_from_boundary_chart hd H hσ hL
    (div_nonneg hB hL.le) ((div_lt_one hL).2 hBL) hN hConn ha hV D hBd

end GeneralMultibrot.ActualPrimitiveParameterRootCertificate
