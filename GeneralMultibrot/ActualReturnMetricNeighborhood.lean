/- Uniform Euclidean neighborhood on which the actual polynomial
return is holomorphic and bounded at the physical continuum's scale.
No polynomial-like filling or extension of a landing map is presumed. -/
module
public import GeneralMultibrot.ActualSmoothMetricSeparation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualMarkedLittleReturn GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem physical_round_cut_off_larger {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){R r:ℝ}(hr:1<r)(hrR:r<R):
    ∀z∉roundInside K θ R,roundPhysicalCut K θ r=ᶠ[𝓝 z] fun _=>0:=by
  intro z hz
  have hk:z∉K:=fun H=>hz (Or.inl H)
  have hN:R≤‖θ z‖:=not_lt.1 fun H=>hz (Or.inr ⟨hk,H⟩)
  have hθ:ContinuousAt θ z:=E.theta_diff.continuousOn.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hk)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hk,
    hθ.norm.eventually_const_lt (hrR.trans_le hN)] with w hw hNw
  exact actual_round_physical_cut_zero hr (fun H=>by rcases H with H|H;exact hw H;exact (not_lt.2 hNw.le) H.2)

/-- The actual component of the ordinary outer collar preimage is
uniformly separated from its complement at the scale of X. The
image bound is likewise at the physical X scale, not absolute size. -/
theorem actual_return_metric_neighborhood {d n:ℕ}(hd:2≤d)(c:ℂ)
    {K D:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)
    {φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (hMap:MapsTo ((criticalIter d c)^[n]) K K)
    {a:ℂ}(ha:a∈K){r R:ℝ}(hr:1<r)(hrR:r<R)
    (hD:IsBounded D)(hVD:roundInside K θ R⊆D)
    {N:ℕ}(hFib:FiberBound ((criticalIter d c)^[n])
      (connectedComponentIn (((criticalIter d c)^[n])⁻¹' D) a) D N)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let U:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' roundInside K θ R) a
    let ε:=Real.exp (-(2*π*((N:ℝ)*roundEnergyBound r L)+1))
    IsOpen U∧K⊆U∧
      (∀p∈K,∀t∈K,∀z∉U,dist p t*ε≤dist p z)∧
      (∀p:ℂ,∀s:ℝ,0<s→K⊆closedBall p s→
        ∀z∈U,dist ((criticalIter d c)^[n] z) p≤s*R):=by
  let F:=((criticalIter d c)^[n])
  let V:=roundInside K θ R
  let U:=connectedComponentIn (F⁻¹'V) a
  let W₀:=connectedComponentIn (F⁻¹'D) a
  let v:=roundPhysicalCut K θ r
  have hR:1<R:=hr.trans hrR
  have hF:Differentiable ℂ F:=LittleCycleDynamics.iterate_holo d c n
  have hFc:=hF.continuous
  have hVo:IsOpen V:=actual_round_inside_open hK E hR
  have hVb:IsBounded V:=hD.subset hVD
  have hVfull:IsPreconnected Vᶜ:=actual_round_inside_full E hR
  have hU:IsOpen U:=(hVo.preimage hFc).connectedComponentIn
  have hUb:IsBounded U:=(iterate_preimage_bounded hd c n hVb).subset (connectedComponentIn_subset _ _)
  have hUf:IsPreconnected Uᶜ:=actual_return_source_full hd hVo hVb hVfull
  have hKV:K⊆F⁻¹'V:=fun z hz=>Or.inl (hMap hz)
  have hKU:K⊆U:=hKc.subset_connectedComponentIn ha hKV
  have hUW:U⊆W₀:=isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hKV ha)) ((connectedComponentIn_subset _ _).trans (preimage_mono hVD))
  have hFib':FiberBound F U V N:=hFib.mapsTo_mono hUW hVD
  have hv:ContDiff ℝ 1 v:=actual_round_physical_cut_contDiff hK E hr
  have hZero:=physical_round_cut_off_larger hK E hr hrR
  have hPu:=physicalPulledCut_contDiff hF hVo a hv hZero
  have hE0:0≤roundEnergyBound r L:=by unfold roundEnergyBound;positivity
  have hEn:=actual_physical_pulled_cut_energy_bound hF hVo a hv hZero hFib' hE0
    (actual_round_physical_cut_energy hK E hr hL0 hL)
  have hOne:∀z∈K,physicalPulledCut U F v z=1:=by
    intro z hz
    rw [physicalPulledCut,if_pos (hKU hz)]
    change roundPhysicalCut K θ r (F z)=1
    rw [roundPhysicalCut,if_pos (hMap hz)]
  have hOut:∀z∉U,physicalPulledCut U F v z=0:=by intro z hz;exact if_neg hz
  refine ⟨hU,hKU,?_,?_⟩
  · intro p hp t ht z hz
    exact actual_smooth_metric_separation hKc hUf hUb hPu hOne hOut (by positivity) hEn hp ht hz
  · intro p s hs hKs z hz
    have hFz:F z∈V:=(connectedComponentIn_subset (F⁻¹' V) a) hz
    rcases hFz with hk|⟨hk,hN⟩
    · exact (mem_closedBall.1 (hKs hk)).trans (le_mul_of_one_le_right hs.le hR.le)
    · have h:=actual_exterior_radius_upper hK E hs hKs (E.theta_maps hk)
      rw [E.right _ hk] at h
      exact h.trans (mul_le_mul_of_nonneg_left hN.le hs.le)

end GeneralMultibrot.ActualCircleEnergySeparation
