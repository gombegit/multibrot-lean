/- At a non-designated normalized co-root of a genuine satellite component,
the exact child-period mark is primitive parabolic and has an analytic
point-and-parameter multiplier graph. No lower-period collision occurs.
Private general-degree continuation repair. -/
module
public import GeneralMultibrot.UnboundedMovingCoroot
public import GeneralMultibrot.UnboundedMovingGoodMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedParentChildStrip
open GeneralMultibrot.UnboundedRamifiedChart GeneralMultibrot.UnboundedA2
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualSatelliteExactTwo
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.UnboundedSatelliteChildChart GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedMovingCoroot GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.LocalPeriodicMultiplier GeneralMultibrot.ParabolicMultiplicity GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.UnboundedInactiveCorootGerm
set_option maxHeartbeats 1400000

theorem actual_inactive_coroot_periodic_mark {d p k:ℕ}(hd:2≤d)(hk:2≤k)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c b:ℂ}(hc:IsCenter d c (p*k))
    (AC:HyperbolicMultiplierChart d (p*k) c){F:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall (0:ℂ) 1))(hEq:EqOn F AC.ψ (ball 0 1))
    (hInj:InjOn F (closedBall (0:ℂ) 1))
    (hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d (F 1) b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d (F 1) b p) k)
    {ζ:ℂ}(hζ:‖ζ‖=1)(hζP:ζ^(d-1)=1)(hζne:ζ≠1):
    ∃ z,ExactPeriodicPoint d (F ζ) z (p*k)∧cycleMultiplier d (F ζ) z (p*k)=1∧
      (ζ,F ζ,z)∈closure (interiorMarkGraph AC):=by
  have hn:=hc.1
  have hN:1<p*k:=by nlinarith [hb.1]
  have hcA:c∈attractingPeriodLocus d (p*k):=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨F₀,hF₀,hEq₀,hInj₀,hFront,_⟩:=AC.continuous_closedDisk_extension hd hcA
  have hFE:EqOn F F₀ (closedBall (0:ℂ) 1):=by
    intro w hw
    have hW:w∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ one_ne_zero]
    have hC:ContinuousOn (fun u=>‖F u-F₀ u‖) (closure (ball 0 1)):=by
      rw [closure_ball _ one_ne_zero];exact (hF.sub hF₀).norm
    have h:=le_on_closure (f:=fun u=>‖F u-F₀ u‖) (g:=fun _=>(0:ℝ))
      (fun u hu=>by rw [hEq hu,hEq₀ hu,sub_self,norm_zero]) hC continuousOn_const hW
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))
  have hBdy:F ζ∈frontier (connectedComponentIn (hyperbolicLocus d) c):=by
    rw [hFE (mem_closedBall_zero_iff.2 hζ.le),←hFront]
    exact ⟨ζ,by rw [mem_sphere_zero_iff_norm];exact hζ,rfl⟩
  obtain ⟨z,hz,hm,hmark⟩:=boundary_tracked_periodic_mark hd hcA AC hF hEq hζ
  rw [hζP] at hm
  let j:=minimalPeriod (criticalIter d (F ζ)) z
  have hzJ:ExactPeriodicPoint d (F ζ) z j:=periodicPoint_minimalPeriod hz
  obtain ⟨q,hq⟩:j∣p*k:=(show IsPeriodicPt (criticalIter d (F ζ)) (p*k) z from hz.2).minimalPeriod_dvd
  have hq0:0<q:=by
    by_contra! h
    have hqz:q=0:=by omega
    rw [hqz,mul_zero] at hq
    exact hn.ne' hq
  have hpow:(cycleMultiplier d (F ζ) z j)^q=1:=by
    rw [←cycleMultiplier_period_mul hzJ.periodic,←hq,hm]
  have hnm:‖cycleMultiplier d (F ζ) z j‖=1:=Complex.norm_eq_one_of_pow_eq_one hpow hq0.ne'
  have hJ:j=p*k:=by
    rcases hyperbolic_boundary_period_options hd hcA hBdy hzJ hnm.le with h|⟨r,hr,hPrimR,hnr⟩
    · exact h.symm
    · exfalso
      obtain ⟨hpar₁,hray₁⟩:=two_ray_satellite hd hk E hE hb hPrim
      obtain ⟨hpar₂,hray₂⟩:=two_ray_satellite hd hr E hE hzJ hPrimR
      have hEq:=actual_two_ray_boundary_unique hd hn E hE hc hN hRoot
        (frontier_subset_closure hBdy) hpar₁ (hnr.symm ▸ hpar₂) hray₁ hray₂
      exact hζne (hInj (mem_closedBall_zero_iff.2 hζ.le) (by simp) hEq.symm)
  have hzN:ExactPeriodicPoint d (F ζ) z (p*k):=hJ ▸ hzJ
  exact ⟨z,hzN,hm,hmark⟩

/-- Exact period also holds for every limit periodic mark at this particular
co-root, by uniqueness of nonrepelling cycles. -/
theorem actual_inactive_coroot_no_collapse {d n:ℕ}(hd:2≤d){c z:ℂ}
    (hz:ExactPeriodicPoint d c z n)(hm:cycleMultiplier d c z n=1)
    {w:ℂ}(hw:PeriodicPointOfPeriod d c w n)(hμ:cycleMultiplier d c w n=1):
    ExactPeriodicPoint d c w n:=by
  let j:=minimalPeriod (criticalIter d c) w
  have hJ:ExactPeriodicPoint d c w j:=periodicPoint_minimalPeriod hw
  obtain ⟨r,hr⟩:j∣n:=(show IsPeriodicPt (criticalIter d c) n w from hw.2).minimalPeriod_dvd
  have hr0:0<r:=by by_contra! h;rw [show r=0 by omega,mul_zero] at hr;exact hw.1.ne' hr
  have hp:(cycleMultiplier d c w j)^r=1:=by rw [←cycleMultiplier_period_mul hJ.periodic,←hr,hμ]
  have hn:‖cycleMultiplier d c w j‖=1:=Complex.norm_eq_one_of_pow_eq_one hp hr0.ne'
  obtain ⟨l,hl⟩:=LevinMixed.nonrepelling_cycles_same_orbit hd hJ hz hn.le (by rw [hm,norm_one])
  have hP:=exact_periodic_shift hJ l
  have he:j=n:=by
    change orbitPoint d c w l=z at hl
    rw [hl] at hP
    exact hP.2.symm.trans hz.2
  exact he ▸ hJ

/-- Pair inverse germ of the exact primitive parabolic multiplier.
Unlike the parameter projection alone, the physical point is unramified. -/
theorem actual_parabolic_inverse_pair {d n:ℕ}(hd:2≤d){c z:ℂ}
    (hz:ExactPeriodicPoint d c z n)(hm:cycleMultiplier d c z n=1):
    ∃ C Z:ℂ→ℂ,AnalyticAt ℂ C 1∧AnalyticAt ℂ Z 1∧C 1=c∧Z 1=z∧
      (∀ᶠ μ in 𝓝 (1:ℂ), ExactPeriodicPoint d (C μ) (Z μ) n∧cycleMultiplier d (C μ) (Z μ) n=μ)∧
      (∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),orbitPoint d v.1 v.2 n=v.2→
        C (cycleMultiplier d v.1 v.2 n)=v.1∧Z (cycleMultiplier d v.1 v.2 n)=v.2):=by
  obtain ⟨χ,hχ0,hχ,hfix,hOrder⟩:=exists_quadratic_parabolic_parameter_branch hd hz hm
  let g:=fun w=>cycleMultiplier d (χ w) w n
  have hg:AnalyticAt ℂ g z:=AnalyticAt.comp (f:=fun w:ℂ=>(χ w,w)) (analyticAt_cycleMultiplier_joint d n (χ z,z)) (hχ.prod analyticAt_id)
  have hg0:g z=1:=by unfold g;rw [hχ0,hm]
  have hgd:=parabolic_branch_multiplier_deriv_ne_zero hd hz hm hχ0 hχ hfix
  let I:=hg.hasStrictDerivAt.localInverse g (deriv g z) z hgd
  have hI:AnalyticAt ℂ I 1:=hg0 ▸ hg.analyticAt_localInverse hgd
  have hI0:I 1=z:=hg0 ▸ (hg.hasStrictDerivAt.eventually_left_inverse hgd).self_of_nhds
  have hInv:∀ᶠ μ in 𝓝 (1:ℂ),g (I μ)=μ:=hg0 ▸ hg.hasStrictDerivAt.eventually_right_inverse hgd
  let Q:=χ∘I
  have hQ:AnalyticAt ℂ Q 1:=hχ.comp_of_eq hI hI0
  have hQ0:Q 1=c:=by simp [Q,hI0,hχ0]
  have hIlim:Tendsto I (𝓝 (1:ℂ)) (𝓝 z):=hI0 ▸ hI.continuousAt.tendsto
  have hQlim:Tendsto Q (𝓝 (1:ℂ)) (𝓝 c):=hQ0 ▸ hQ.continuousAt.tendsto
  have hPer:∀ᶠ μ in 𝓝 (1:ℂ),orbitPoint d (Q μ) (I μ) n=I μ:=hIlim.eventually hfix
  have hExact:=exact_period_eventually hz hQlim hIlim hPer
  have hχeq:=eventual_parameter_eq_branch hχ0 hχ.continuousAt hfix
    (LevinMixed.parabolic_parameterSlope_ne_zero hd hz hm)
  have hInverse:=hg.hasStrictDerivAt.eventually_left_inverse hgd
  have hGet:∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),I (g v.2)=v.2:=
    (show Tendsto (Prod.snd:ℂ × ℂ→ℂ) (𝓝 (c,z)) (𝓝 z) from continuous_snd.continuousAt.tendsto).eventually hInverse
  refine ⟨Q,I,hQ,hI,hQ0,hI0,hExact.and hInv,?_⟩
  filter_upwards [hχeq,hGet] with v hv hi hperiod
  have hc:=hv hperiod
  have he:cycleMultiplier d v.1 v.2 n=g v.2:=by unfold g;rw [hc]
  rw [he]
  exact ⟨by change χ (I (g v.2))=v.1;rw [hi,←hc],hi⟩

/-- The germ is pinned to the SAME physical normalized parameter chart,
using the actual cluster of interior marks. -/
theorem actual_tracked_parabolic_good_mark {d n:ℕ}(hd:2≤d){c z ζ:ℂ}
    (A:HyperbolicMultiplierChart d n c){Ψ:ℂ→ℂ}(hΨ:AnalyticAt ℂ Ψ ζ)
    (hEq:EqOn Ψ A.ψ (ball 0 1))(hζ:‖ζ‖=1)(hζP:ζ^(d-1)=1)
    (hz:ExactPeriodicPoint d (Ψ ζ) z n)(hm:cycleMultiplier d (Ψ ζ) z n=1)
    (hTracked:(ζ,Ψ ζ,z)∈closure (interiorMarkGraph A)):
    GoodMark d n Ψ ζ z:=by
  obtain ⟨Q,Y,hQ,hY,hQ0,hY0,hP,hEval⟩:=actual_parabolic_inverse_pair hd hz hm
  let L:=𝓝[interiorMarkGraph A] (ζ,Ψ ζ,z)
  have hL:L.NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hTracked
  have hG:∀ᶠ v in L,v∈interiorMarkGraph A:=self_mem_nhdsWithin
  have hwlim:Tendsto (Prod.fst:ℂ × ℂ × ℂ→ℂ) L (𝓝 ζ):=continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hclim:Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.1) L (𝓝 (Ψ ζ)):=(continuous_fst.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzlim:Tendsto (fun v : ℂ × ℂ × ℂ=>v.2.2) L (𝓝 z):=(continuous_snd.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heval:∀ᶠ v : ℂ × ℂ × ℂ in L,orbitPoint d v.2.1 v.2.2 n=v.2.2→
      Q (cycleMultiplier d v.2.1 v.2.2 n)=v.2.1∧Y (cycleMultiplier d v.2.1 v.2.2 n)=v.2.2:=
    (hclim.prodMk_nhds hzlim).eventually hEval
  let Q':ℂ→ℂ:=fun w=>Q (w^(d-1))
  have hQ'a:AnalyticAt ℂ Q' ζ:=hQ.comp_of_eq (analyticAt_id.fun_pow (d-1)) hζP
  have hE:∀ᶠ v : ℂ × ℂ × ℂ in L,Q' v.1=Ψ v.1:=by
    filter_upwards [hG,heval] with v hv he
    have hh:=he hv.2.2.1.periodic.2
    change Q (v.1^(d-1))=Ψ v.1
    rw [←hv.2.2.2,hh.1,hEq hv.1]
    exact hv.2.1
  have hNe:∀ᶠ v : ℂ × ℂ × ℂ in L,v.1≠ζ:=hG.mono fun v hv h=>by
    have hh:=mem_ball_zero_iff.1 hv.1
    rw [h,hζ] at hh
    exact (lt_irrefl _) hh
  have hWpunct:Tendsto (Prod.fst:ℂ × ℂ × ℂ→ℂ) L (𝓝[≠] ζ):=tendsto_nhdsWithin_iff.2 ⟨hwlim,hNe⟩
  have hFreq:∃ᶠ w in 𝓝[≠] ζ,Q' w=Ψ w:=hWpunct.frequently (p:=fun w=>Q' w=Ψ w) hE.frequently
  have hIdent:Q'=ᶠ[𝓝 ζ] Ψ:=(hQ'a.frequently_eq_iff_eventually_eq hΨ).1 hFreq
  let Y':ℂ→ℂ:=fun w=>Y (w^(d-1))
  have hY'a:AnalyticAt ℂ Y' ζ:=hY.comp_of_eq (analyticAt_id.fun_pow (d-1)) hζP
  have hY'0:Y' ζ=z:=by simp [Y',hζP,hY0]
  have hPowlim:Tendsto (fun w : ℂ=>w^(d-1)) (𝓝 ζ) (𝓝 (1:ℂ)):=hζP ▸ (continuous_id.pow (d-1)).continuousAt.tendsto
  refine ⟨Y',hY'a,hY'0,?_⟩
  filter_upwards [hIdent,hPowlim.eventually hP] with w hw hp
  change Q (w^(d-1))=Ψ w at hw
  rw [hw] at hp
  exact hp

/-- All phases of a genuine satellite component inactive co-root are
good marks of the physical chart. -/
theorem actual_inactive_coroot_good_mark {d p k:ℕ}(hd:2≤d)(hk:2≤k)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c b:ℂ}(hc:IsCenter d c (p*k))
    (A:HyperbolicMultiplierChart d (p*k) c){F Ψ:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall (0:ℂ) 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hInj:InjOn F (closedBall (0:ℂ) 1))
    (hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d (F 1) b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d (F 1) b p) k)
    {ζ:ℂ}(hζ:‖ζ‖=1)(hζP:ζ^(d-1)=1)(hζne:ζ≠1)(hΨ:AnalyticAt ℂ Ψ ζ)
    (hΨEq:EqOn Ψ A.ψ (ball 0 1))(hΨζ:Ψ ζ=F ζ)
    {z:ℂ}(hz:PeriodicPointOfPeriod d (Ψ ζ) z (p*k))(hm:cycleMultiplier d (Ψ ζ) z (p*k)=1):
    GoodMark d (p*k) Ψ ζ z:=by
  obtain ⟨z₀,hz₀,hm₀,hTracked⟩:=actual_inactive_coroot_periodic_mark hd hk E hE hc A hF hEq hInj hRoot hb hPrim hζ hζP hζne
  rw [←hΨζ] at hz₀ hm₀ hTracked
  have hzE:=actual_inactive_coroot_no_collapse hd hz₀ hm₀ hz hm
  obtain ⟨l,hl⟩:=LevinMixed.nonrepelling_cycles_same_orbit hd hz₀ hzE (by rw [hm₀,norm_one]) (by rw [hm,norm_one])
  obtain ⟨Y,hY,hY0,hG⟩:=actual_tracked_parabolic_good_mark hd A hΨ hΨEq hζ hζP hz₀ hm₀ hTracked
  let Z:=fun w=>orbitPoint d (Ψ w) (Y w) l
  have hZ:AnalyticAt ℂ Z ζ:=AnalyticAt.comp (f:=fun w:ℂ=>(Ψ w,Y w)) (analyticAt_orbitPoint_joint d l (Ψ ζ,Y ζ)) (hΨ.prod hY)
  have hZ0:Z ζ=z:=by unfold Z;rw [hY0];exact hl
  refine ⟨Z,hZ,hZ0,?_⟩
  filter_upwards [hG] with w hw
  exact ⟨exact_periodic_shift hw.1 l,(cycleMultiplier_periodic_shift hw.1.periodic l).trans hw.2⟩

end GeneralMultibrot.UnboundedInactiveCorootGerm
