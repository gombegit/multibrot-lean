/- The entire ordinary exterior low collar of the genuine parent
lies in the actual return source component. Pockets are retained,
not replaced by a Euclidean neighborhood or a boundary limit. -/
module
public import GeneralMultibrot.ActualGenericExteriorMetricCollar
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

theorem roundPhysicalCut_one_near {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){r:ℝ}(hr:1<r){z:ℂ}(hz:z∈K):
    roundPhysicalCut K θ r=ᶠ[𝓝 z] fun _=>1:=by
  have hS:1<Real.sqrt ((r^2+1)/2):=by
    apply (Real.lt_sqrt (by norm_num)).2;nlinarith
  filter_upwards [E.near hz hS] with w hw
  by_cases hk:w∈K
  · exact if_pos hk
  · rw [roundPhysicalCut,if_neg hk]
    apply roundStep_one hr
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 (hw hk).le |>.trans
      (Real.sq_sqrt (by nlinarith :0≤(r^2+1)/2)).le

theorem actual_return_round_neighborhood {d n:ℕ}(hd:2≤d)(c:ℂ)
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
    roundInside K θ (1+ε)⊆U:=by
  intro U ε
  let F:=((criticalIter d c)^[n])
  let V:=roundInside K θ R
  let W₀:=connectedComponentIn (F⁻¹'D) a
  let v:=roundPhysicalCut K θ r
  let u:=physicalPulledCut U F v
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
  have hu:ContDiff ℝ 1 u:=physicalPulledCut_contDiff hF hVo a hv hZero
  have hE0:0≤roundEnergyBound r L:=by unfold roundEnergyBound;positivity
  have hEn:=actual_physical_pulled_cut_energy_bound hF hVo a hv hZero hFib' hE0
    (actual_round_physical_cut_energy hK E hr hL0 hL)
  have hNear:∀z∈K,u=ᶠ[𝓝 z] fun _=>1:=by
    intro z hz
    have hh:∀ᶠ w in 𝓝 z,v (F w)=1:=
      hFc.continuousAt.eventually (roundPhysicalCut_one_near E hr (hMap hz))
    filter_upwards [hU.mem_nhds (hKU hz),hh] with w hw hval
    exact (if_pos hw).trans hval
  have hOut:∀z∉U,u z=0:=by intro z hz;exact if_neg hz
  intro z hz
  by_contra hzu
  have H:=actual_generic_exterior_metric_separation hKU hUb hUf hu hNear hOut E
    (by positivity : 0≤(N:ℝ)*roundEnergyBound r L) hEn hzu
  rcases hz with hz|hz
  · exact hzu (hKU hz)
  · exact (not_le.2 hz.2) H

end GeneralMultibrot.ActualCircleEnergySeparation
