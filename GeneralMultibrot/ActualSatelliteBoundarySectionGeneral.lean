/- Actual born satellite-cycle local section on a physical simply
connected wake side, with true exact period. The ramified physical
parameter graph is the checked complete graph from the general-d
satellite coefficient factorization. -/
module
public import GeneralMultibrot.SatelliteChildPeriod
public import GeneralMultibrot.ActualBoundaryPowerSection
public import GeneralMultibrot.ActualSatelliteLocalRootCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.SatelliteMultiplicity
open GeneralMultibrot.UnboundedSatelliteBifurcation GeneralMultibrot.UnboundedSatelliteDescent
open GeneralMultibrot.ActualBoundaryPowerSection
namespace GeneralMultibrot.ActualSatelliteBoundarySectionGeneral
set_option maxHeartbeats 2000000

theorem actual_satellite_boundary_section_general {d p q:ℕ}(hd:2 ≤ d)(hq:2 ≤ q)
    {U:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {r b:ℂ}(hr:r∉U)(hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) q):
    ∃ ε>0,∃ X:ℂ→ℂ,ContinuousOn X (U∩ball r ε)∧
      Tendsto X (𝓝[U]r) (𝓝 b)∧
      Tendsto (fun c=>cycleMultiplier d c (X c) (p*q)) (𝓝[U]r) (𝓝 1)∧
      ∀ c ∈ U ∩ ball r ε,ExactPeriodicPoint d c (X c) (p*q):=by
  have hq0:0 < q:=by omega
  have hm0:cycleMultiplier d r b p≠0:=hPrim.ne_zero hq0.ne'
  have hm1:cycleMultiplier d r b p≠1:=by
    intro h
    exact (by omega:¬q ≤ 1) (Nat.le_of_dvd one_pos
      (hPrim.dvd_of_pow_eq_one _ (by rw [pow_one,h])))
  have hmn:‖cycleMultiplier d r b p‖=1:=
    Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one hq0.ne'
  obtain ⟨γ,hγ0,hγ,hfix⟩:=exists_analytic_periodic_branch hb.periodic.2 hm1
  have hDer:=Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hb
    hγ0 hγ hfix hm0 hm1 hmn.le
  obtain ⟨hl,hh⟩:=actual_satellite_coefficients hd hq hb hPrim
  have hlow:∀ i : ℕ, 2 ≤ i → i ≤ q →movedCoefficient d (p*q) γ i r=0:=by
    intro i hi hiq
    unfold movedCoefficient
    rw [hγ0]
    exact hl i hi hiq
  have hhigh:movedCoefficient d (p*q) γ (q+1) r≠0:=by
    unfold movedCoefficient
    rw [hγ0]
    exact hh
  have hroot:(cycleMultiplier d r (γ r) p)^q=1:=by rw [hγ0];exact hPrim.pow_eq_one
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hGraph,_,_,_⟩:=
    actual_satellite_parameter_graph_complete hd hb.1 hq0 hq0 hγ hfix hroot hDer hlow hhigh
  let A:=fun c=>cycleMultiplier d c (γ c) p ^ q-1
  have hA:AnalyticAt ℂ A r:=(analyticAt_branch_multiplier hγ |>.pow q).sub analyticAt_const
  have hA0:A r=0:=sub_eq_zero.2 hroot
  have hL:AnalyticAt ℂ (fun c=>cycleMultiplier d c (γ c) p) r:=analyticAt_branch_multiplier hγ
  have hAd:deriv A r≠0:=by
    have hD := ((hL.differentiableAt.hasDerivAt.pow q).sub_const 1).deriv
    have hD' : deriv A r=(q:ℂ)*(cycleMultiplier d r (γ r) p)^(q-1)*
        deriv (fun c=>cycleMultiplier d c (γ c) p) r := by
      simpa only [A,Pi.pow_apply] using hD
    rw [hD']
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hq0.ne')
      (pow_ne_zero _ ((by rw [hγ0]; exact hm0)))) hDer
  obtain ⟨e,he,S,hSc,hSt,hS⟩:=actual_boundary_power_section hUo hUs hr hq0 hA hA0 hAd
  let X:=Z ∘ S
  have hCt:Tendsto C (𝓝 0) (𝓝 r):=hC0 ▸ hC.continuousAt.tendsto
  have hZt:Tendsto Z (𝓝 0) (𝓝 b):=(hZ0.trans hγ0) ▸ hZ.continuousAt.tendsto
  have hXt:Tendsto X (𝓝[U]r) (𝓝 b):=hZt.comp hSt
  have hCS:Tendsto (C ∘ S) (𝓝[U]r) (𝓝 r):=hCt.comp hSt
  let I:=hA.hasStrictDerivAt.localInverse A (deriv A r) r hAd
  have hInv:∀ᶠ c in 𝓝 r,I (A c)=c:=hA.hasStrictDerivAt.eventually_left_inverse hAd
  have hSnear:∀ᶠ c in 𝓝[U]r,S c^q=A c∧S c≠0:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds r he)]
      with c hc hc' using hS c ⟨hc,hc'⟩
  have hSec:∀ᶠ c in 𝓝[U]r,C (S c)=c∧orbitPoint d c (X c) (p*q)=X c∧X c≠γ c:=by
    filter_upwards [hSt.eventually hGraph,hSnear,hCS.eventually hInv,nhdsWithin_le_nhds hInv]
      with c hG hS' hIC hIc
    have hAA:A (C (S c))=A c:=hG.1.trans hS'.1
    have hCeq:C (S c)=c:=by
      change I (A (C (S c)))=C (S c) at hIC
      rw [←hIC,hAA,hIc]
    refine ⟨hCeq,?_,?_⟩
    · have h:=hG.2.1
      rwa [hCeq] at h
    · have h:=hG.2.2 hS'.2
      rwa [hCeq] at h
  have hPair:Tendsto (fun c=>(c,X c)) (𝓝[U]r) (𝓝 (r,b)):=
    (show Tendsto (id:ℂ→ℂ) (𝓝[U]r) (𝓝 r) from nhdsWithin_le_nhds).prodMk_nhds hXt
  have hγt:Tendsto γ (𝓝[U]r) (𝓝 b):=hγ0 ▸ hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hExact:∀ᶠ c in 𝓝[U]r,ExactPeriodicPoint d c (X c) (p*q):=
    satellite_child_exact_period_eventually hq hb hPrim
      (show Tendsto (id:ℂ→ℂ) (𝓝[U]r) (𝓝 r) from nhdsWithin_le_nhds) hXt hγt
      (hSec.mono fun _ h=>h.2.1) (nhdsWithin_le_nhds hfix) (hSec.mono fun _ h=>h.2.2)
  have hZnear:=hSt.eventually hZ.eventually_analyticAt
  obtain ⟨δ,hδ,hδN⟩:=Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (hExact.and hZnear))
  have hμr:cycleMultiplier d r b (p*q)=1:=by
    rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hμt:Tendsto (fun c=>cycleMultiplier d c (X c) (p*q)) (𝓝[U]r) (𝓝 1):=by
    rw [←hμr]
    exact ((continuous_cycleMultiplier_joint d (p*q)).tendsto _).comp hPair
  refine ⟨min e δ,lt_min he hδ,X,?_,hXt,hμt,?_⟩
  · intro c hc
    have hcδ: c∈ball r δ:=ball_subset_ball (min_le_right _ _) hc.2
    have hce: c∈ball r e:=ball_subset_ball (min_le_left _ _) hc.2
    exact (hδN c hcδ hc.1).2.continuousAt.comp_continuousWithinAt
      ((hSc c ⟨hc.1,hce⟩).mono (inter_subset_inter_right U (ball_subset_ball (min_le_left _ _))))
  · intro c hc
    exact (hδN c (ball_subset_ball (min_le_right _ _) hc.2) hc.1).1

end GeneralMultibrot.ActualSatelliteBoundarySectionGeneral
