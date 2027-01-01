/- Genuine co-root stationary points of the entire child conformal
chart. A second satellite mark would give a second double-ray root,
contradicting the checked finite actual ray census. The exact remaining
neutral period is therefore n and the inverse chart ramifies. -/
module
public import GeneralMultibrot.UnboundedAllSheetRamification
public import GeneralMultibrot.UnboundedAnnularNoncriticality
public import GeneralMultibrot.UnboundedParentChildStrip
public import GeneralMultibrot.ActualRootDoubleRayUnique
public import GeneralMultibrot.ActualSatelliteExactTwo
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedParentChildStrip
open GeneralMultibrot.UnboundedRamifiedChart GeneralMultibrot.UnboundedA2
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualSatelliteExactTwo
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.UnboundedSatelliteChildChart GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.UnboundedMovingCoroot
set_option maxHeartbeats 1200000

lemma two_ray_satellite {d p k:ℕ}(hd:2≤d)(hk:2≤k)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c b:ℂ}
    (hb:ExactPeriodicPoint d c b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d c b p) k):
    (∃ z,PeriodicPointOfPeriod d c z (p*k)∧cycleMultiplier d c z (p*k)=1)∧
    ∃ u v,u≠v∧PeriodicLanded E c u∧PeriodicLanded E c v:=by
  obtain ⟨u,v,huv,hu,hv,huP,hvP,_,_,huL,hvL,_⟩:=actual_satellite_exactly_two_parameter_rays hd hk E hE hb hPrim
  have hp:0<p*k:=Nat.mul_pos hb.1 (by omega)
  refine ⟨⟨b,⟨hp,(show IsPeriodicPt (criticalIter d c) p b from hb.periodic.2).mul_const k⟩,?_⟩,
    u,v,huv,⟨hu,⟨p*k,hp,huP⟩,huL⟩,⟨hv,⟨p*k,hp,hvP⟩,hvL⟩⟩
  rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]

theorem actual_satellite_coroot_derivative {d p k:ℕ}(hd:2≤d)(hk:2≤k)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){c b:ℂ}(hc:IsCenter d c (p*k))
    (AC:HyperbolicMultiplierChart d (p*k) c){F Ψ:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall (0:ℂ) 1))(hEq:EqOn F AC.ψ (ball 0 1))
    (hInj:InjOn F (closedBall (0:ℂ) 1))
    (hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d (F 1) b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d (F 1) b p) k)
    {e:ℝ}(he:0<e)(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hΨEq:EqOn Ψ AC.ψ (ball 0 1))
    {ζ:ℂ}(hζ:‖ζ‖=1)(hζP:ζ^(d-1)=1)(hζne:ζ≠1):deriv Ψ ζ=0:=by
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
  obtain ⟨z,hz,hm,_⟩:=boundary_tracked_periodic_mark hd hcA AC hF hEq hζ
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
  obtain ⟨R,hR,hReg⟩:=actual_uniform_annular_noncriticality hd
  have hCrit:∀v∈exactMarkedLocus d (p*k) (ball (1:ℂ) R\{1}),∀γ:ℂ→ℂ,
      γ v.1=v.2→AnalyticAt ℂ γ v.1→
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) (p*k)=γ a)→
      deriv (fun a=>cycleMultiplier d a (γ a) (p*k)) v.1≠0:=by
    intro v hv
    refine hReg (p*k) hn v ⟨hv.1,?_,hv.2.2⟩
    have hh:=abs_norm_sub_norm_le (markedMultiplier d (p*k) v) 1
    rw [norm_one] at hh
    exact hh.trans_lt (mem_ball_iff_norm.1 hv.2.1)
  obtain ⟨P,hP,hP1,hMatch,_,_⟩:=actual_neutral_component_chart_continuation_regular hd hR hcA AC hF hEq hζ hζP hCrit
  let r:=min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hr:0<r:=by
    have hD:0<((d-1:ℕ):ℝ):=Nat.cast_pos.2 (by omega)
    unfold r;positivity
  obtain ⟨hP0,hOrder⟩:=actual_genuine_root_chart_order hd hcA AC hF hEq hζ hζP rfl hzN hm hr
    (hP 1 (mem_ball_self hR)) hMatch
  have hD:deriv P 1=0:=(order_two_derivative (hP 1 (mem_ball_self hR)) (by rwa [hP0])).1
  let Q:ℂ→ℂ:=fun w=>P (w^(d-1))
  have hQa:AnalyticAt ℂ Q ζ:=by
    exact (hP 1 (mem_ball_self hR)).comp_of_eq (analyticAt_id.fun_pow (d-1)) hζP
  have hΨa:AnalyticAt ℂ Ψ ζ:=hΨ ζ (mem_ball_zero_iff.2 (by linarith))
  have hG:=boundary_cap_germs_eq hζ hΨa hQa hr
    (fun w hw=>(hΨEq hw.2).trans (hMatch hw).symm)
  rw [hG.deriv_eq]
  have hMem:ζ^(d-1)∈ball (1:ℂ) R:=by rw [hζP];exact mem_ball_self hR
  have hQder:deriv Q ζ=deriv P (ζ^(d-1))*(((d-1:ℕ):ℂ)*ζ^(d-1-1)) :=
    (((hP _ hMem).differentiableAt.hasDerivAt).comp ζ (hasDerivAt_pow (d-1) ζ)).deriv
  rw [hQder,hζP,hD,zero_mul]

end GeneralMultibrot.UnboundedMovingCoroot
